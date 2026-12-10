(*@Title*)
(* The Integrity Economy of the Cleaner Wrasse *)

(*@Subtitle*)
(* Companion notebook to the DESE71019 Modelling and Simulation report (Imperial College London, 2026/27) *)

(*@Text*)
(* How to run: Evaluation > Evaluate Notebook. The notebook rebuilds every number and figure quoted in the report, and the final section writes all figures as PNG files into a figures folder next to this notebook. Sections follow the report: shared definitions and the numerical-methods check (Level 0), the systems diagram, then Levels 1 to 4, the interventions and the ensembles. The same code as plain text (convenient for reading diffs, or running with wolframscript) is in CleanerWrasse.wl in the repository. Repository: https://github.com/The0mniscient/cleaner-wrasse-model *)

(*@Section*)
(* 0. Shared definitions *)

(*@Text*)
(* One shared definitions block: file paths and a figure registry (figures are collected by name and written to disk in the final section), the plot style, and the ODE solvers. Every model level below uses only these definitions plus its own equations, and the same block is pasted unchanged at the top of every remote run used to check results. *)

(*@Input*)
ClearAll["Global`*"];
$cwDir = Quiet@Check[If[$FrontEnd =!= Null, NotebookDirectory[], DirectoryName[$InputFileName]], Directory[]];
If[! StringQ[$cwDir] || $cwDir === "", $cwDir = Directory[]];
$figDir = FileNameJoin[{$cwDir, "figures"}];
figures = <||>; (* figure registry: name -> graphic *)
registerFig[name_String, g_] := (figures[name] = g; g);
cwCol = <|"honest" -> RGBColor[0.10, 0.50, 0.35], "cheat" -> RGBColor[0.75, 0.22, 0.17], "tactful" -> RGBColor[0.18, 0.43, 0.71], "clients" -> RGBColor[0.72, 0.53, 0.04], "grey" -> GrayLevel[0.45]|>;
cwStyle = {Frame -> True, Axes -> False, FrameStyle -> Directive[GrayLevel[0.25], 12], LabelStyle -> Directive[GrayLevel[0.1], FontFamily -> "Arial", 12], ImageSize -> 380};

(*@Subsection*)
(* 0.1 Solvers *)

(*@Text*)
(* The fixed-step Euler and RK4 updates and the adaptive Runge-Kutta-Fehlberg 4(5) update follow the module notebook Pendula_and_Runge_Kutta/RKF45.nb (fourier-space/Modelling-and-Simulation) and keep its conventions: f[t] @@ y returns dy/dt as a list, and a state is {t, y} (fixed step) or {t, y, h} (adaptive). RKF45 uses the course coefficients, advances with the fifth-order solution and controls the step with the embedded error estimate. Two safeguards are added: the error estimate is floored at 1e-16 (no division by zero) and the step may grow by at most 4x per step. ndSolve wraps Mathematica's NDSolve for the same right-hand sides, so the two families of solvers can be checked against each other. *)

(*@Input*)
updateEF = Function[{f, h}, Function[state, Module[{t = state[[1]], y = state[[2]]}, {t + h, y + h f[t] @@ y}]]];
updateRK4 = Function[{f, h}, Function[state, Module[{k1, k2, k3, k4, t = state[[1]], y = state[[2]]},
     k1 = f[t] @@ y;
     k2 = f[t + h/2] @@ (y + h/2 k1);
     k3 = f[t + h/2] @@ (y + h/2 k2);
     k4 = f[t + h] @@ (y + h k3);
     {t + h, y + h (k1 + 2 k2 + 2 k3 + k4)/6}]]];
rkfB = N[{{2/9}, {1/12, 1/4}, {69/128, -243/128, 135/64}, {-17/12, 27/4, -27/5, 16/15}, {65/432, -5/16, 13/16, 4/27, 5/144}}];
rkfA = Total /@ rkfB;
rkfC = N[{1/9, 0, 9/20, 16/45, 1/12, 0}];
rkfCHat = N[{47/450, 0, 12/25, 32/225, 1/30, 6/25}];
rkfStages[f_, t_, y_, h_] := Module[{k = {f[t] @@ y}},
   Do[AppendTo[k, f[t + rkfA[[i]] h] @@ (y + h rkfB[[i]] . k)], {i, 5}];
   k];
updateRKF45prime = Function[{f, tol}, Function[state, Module[{t, y, h, k, err, hNext},
     {t, y, h} = state[[1 ;; 3]];
     k = rkfStages[f, t, y, h];
     err = Max[Abs[h (rkfC - rkfCHat) . k]];
     hNext = 0.9 h Min[4., (tol/Max[err, 10.^-16])^(1/5)]; (* safeguards *)
     If[err > tol, {t, y, hNext, True}, {t + h, y + h rkfCHat . k, hNext, False}]]]];
updateRKF45 = Function[{f, tol}, Function[state, Most[NestWhile[updateRKF45prime[f, tol], Append[state, True], Last]]]];
rkf45Solve[f_, y0_List, tEnd_, tol_, h0_: 0.01] := NestWhileList[updateRKF45[f, tol], {0., N[y0], h0}, #[[1]] < tEnd &];
fixedSolve[update_, f_, y0_List, h_, tEnd_] := NestList[update[f, h], {0., N[y0]}, Round[tEnd/h]];
ndSolve[f_, y0_List, tEnd_, opts___] := Module[{n = Length[y0], u, t},
   NDSolveValue[Join[Thread[Table[u[i]'[t], {i, n}] == f[t] @@ Table[u[i][t], {i, n}]], Thread[Table[u[i][0], {i, n}] == y0]],
    Table[u[i], {i, n}], {t, 0, tEnd}, opts]];

(*@Section*)
(* 1. Numerical methods check (Level 0) *)

(*@Text*)
(* Before any model is trusted, the solvers are tested on two problems with known answers. Test A is a two-strategy replicator equation with a constant payoff gap g, dx/dt = x(1 - x) g, whose exact solution is logistic. Test B is the zero-sum rock-paper-scissors replicator system, whose orbits are closed neutral cycles that conserve H = x1 x2 x3. Test B matters for Level 3: a solver that leaks H turns neutral cycles into spirals, and could fake a limit cycle or an unstable mix. *)

(*@Subsection*)
(* 1.1 Test A: accuracy and cost against an exact solution *)

(*@Input*)
gapA = 1.; xA0 = 0.01; tA = 20.;
fA = Function[t, Function[{x}, {x (1 - x) gapA}]];
exactA[t_] := xA0 Exp[gapA t]/(1 - xA0 + xA0 Exp[gapA t]);
tolList = 10.^-Range[3, 10];
testA = Table[Module[{traj = rkf45Solve[fA, {xA0}, tA, tol]},
    <|"tol" -> tol, "steps" -> Length[traj] - 1,
     "maxErr" -> Max[Abs[traj[[All, 2, 1]] - (exactA /@ traj[[All, 1]])]]|>], {tol, tolList}];
slopeSteps = LinearModelFit[Log10[{#tol, #steps} & /@ testA], s, s]["BestFitParameters"][[2]];
slopeErr = LinearModelFit[Log10[{#tol, #maxErr} & /@ testA], s, s]["BestFitParameters"][[2]];
gridA = Subdivide[0., tA, 400];
ndA6 = First@ndSolve[fA, {xA0}, tA, PrecisionGoal -> 6, AccuracyGoal -> 6];
ndA10 = First@ndSolve[fA, {xA0}, tA, PrecisionGoal -> 10, AccuracyGoal -> 10];
rkA8 = rkf45Solve[fA, {xA0}, tA, 10.^-8];
checkA = <|
   "NDSolve goal 1e-6 vs exact" -> Max@Abs[ndA6 /@ gridA - exactA /@ gridA],
   "NDSolve goal 1e-10 vs exact" -> Max@Abs[ndA10 /@ gridA - exactA /@ gridA],
   "NDSolve 1e-6 vs NDSolve 1e-10" -> Max@Abs[ndA6 /@ gridA - ndA10 /@ gridA],
   "RKF45 tol 1e-8 vs NDSolve 1e-10" -> Max@Abs[Cases[rkA8, {t_, {x_}, _} /; t <= tA :> x - ndA10[t]]]|>;
{Dataset[testA], <|"slope of log steps vs log tol" -> slopeSteps, "slope of log error vs log tol" -> slopeErr|>, checkA}

(*@Subsection*)
(* 1.2 Test B: conservation on neutral cycles *)

(*@Input*)
payRPS = {{0, -1, 1}, {1, 0, -1}, {-1, 1, 0}};
fB = Function[t, Function[{x1, x2, x3}, Module[{x = {x1, x2, x3}}, x (payRPS . x - x . payRPS . x)]]];
xB0 = {0.5, 0.3, 0.2}; tB = 200.;
hRPS[x_] := Times @@ x;
drift[traj_] := {traj[[All, 1]], hRPS /@ traj[[All, 2]]/hRPS[xB0] - 1};
trajB = <|
   "Euler, h = 0.01" -> fixedSolve[updateEF, fB, xB0, 0.01, tB],
   "RK4, h = 0.1" -> fixedSolve[updateRK4, fB, xB0, 0.1, tB],
   "RKF45, tol 1e-6" -> rkf45Solve[fB, xB0, tB, 10.^-6],
   "RKF45, tol 1e-9" -> rkf45Solve[fB, xB0, tB, 10.^-9]|>;
ndB = ndSolve[fB, xB0, tB, PrecisionGoal -> 10, AccuracyGoal -> 10];
trajB["NDSolve, 1e-10"] = Table[{t, Through[ndB[t]]}, {t, 0., tB, 0.1}];
checkB = Map[Function[traj, <|"steps" -> Length[traj] - 1,
      "final H drift" -> Last[drift[traj][[2]]],
      "max abs(sum - 1)" -> Max[Abs[Total /@ traj[[All, 2]] - 1]]|>], trajB];
Dataset[checkB]

(*@Subsection*)
(* 1.3 Run time *)

(*@Input*)
timing = <|"NDSolve, test B, t from 0 to 200" -> First@AbsoluteTiming[ndSolve[fB, xB0, tB]],
   "RKF45 tol 1e-6, test B" -> First@AbsoluteTiming[rkf45Solve[fB, xB0, tB, 10.^-6]]|>

(*@Subsection*)
(* 1.4 Figure: accuracy, cost and conservation *)

(*@Input*)
thin[l_] := l[[1 ;; -1 ;; Max[1, Floor[Length[l]/400]]]];
panelA = ListLogLogPlot[{{#tol, #maxErr} & /@ testA, {#tol, #tol} & /@ testA}, Joined -> True, ImageSize -> 340,
   PlotMarkers -> {Automatic, None}, PlotStyle -> {cwCol["tactful"], Directive[cwCol["grey"], Dashed]},
   FrameLabel -> {"RKF45 tolerance", "max error vs exact solution"}, PlotLabel -> "(a) Test A: accuracy",
   PlotLegends -> Placed[{"RKF45", "error = tolerance"}, {0.32, 0.85}], Sequence @@ cwStyle];
panelB = ListLogLogPlot[{#tol, #steps} & /@ testA, Joined -> True, ImageSize -> 340, PlotMarkers -> Automatic, PlotStyle -> cwCol["tactful"],
   FrameLabel -> {"RKF45 tolerance", "accepted steps"}, PlotLabel -> "(b) Test A: cost",
   Epilog -> Inset[Style["fitted slope " <> ToString[Round[slopeSteps, 0.01]], 12, FontFamily -> "Arial"], Scaled[{0.62, 0.85}]], Sequence @@ cwStyle];
panelC = ListLogPlot[Values@Map[Function[traj, With[{d = drift[traj]}, thin@Rest@Transpose[{d[[1]], Abs[d[[2]]]}]]], trajB],
   Joined -> True, ImageSize -> {520, 250}, AspectRatio -> Full, PlotRange -> {10.^-13, 3},
   PlotStyle -> {cwCol["cheat"], cwCol["clients"], cwCol["tactful"], Directive[cwCol["tactful"], Dashed], cwCol["honest"]},
   FrameLabel -> {"time", "|H(t)/H(0) - 1|"}, PlotLabel -> "(c) Test B: conservation of H",
   PlotLegends -> Placed[Keys[trajB], Right], Sequence @@ cwStyle];
registerFig["fig02_numerics", Grid[{{GraphicsRow[{panelA, panelB}, Spacings -> 10]}, {panelC}}, Alignment -> Left, Spacings -> {0, 1}]]

(*@Section*)
(* 2. Systems diagram *)

(*@Text*)
(* Who affects whom in the full model. Fill colours mark the level at which each ingredient enters. A + or - sign gives the direction of the effect on the payoff gap for cheating, or on the variable the arrow points to. Dashed arrows close the Level 4 feedback loop, in which the colony's behaviour changes the client population that judges it. *)

(*@Input*)
lvlCol = {RGBColor[0.85, 0.91, 0.98], RGBColor[0.86, 0.95, 0.86], RGBColor[0.94, 0.89, 0.98], RGBColor[0.99, 0.90, 0.78]};
ivCol = RGBColor[0.42, 0.24, 0.58];
node[{x_, y_}, {w_, h_}, lines_List, col_] := {EdgeForm[Directive[GrayLevel[0.35], AbsoluteThickness[1]]], FaceForm[col],
   Rectangle[{x - w/2, y - h/2}, {x + w/2, y + h/2}, RoundingRadius -> 0.12],
   Text[Column[Prepend[Style[#, 13, FontFamily -> "Arial", GrayLevel[0.15]] & /@ Rest[lines], Style[First[lines], 14.5, Bold, FontFamily -> "Arial"]],
     Alignment -> Center, Spacings -> 0.15], {x, y}]};
link[p1_, p2_, lab_String, off_: {-1.8, 0}, dashed_: False] := {GrayLevel[0.25], AbsoluteThickness[1.4],
   If[dashed, AbsoluteDashing[{6, 4}], AbsoluteDashing[{}]], Arrowheads[0.017], Arrow[{p1, p2}],
   Text[Style[lab, If[StringLength[lab] <= 1, 18, 12], If[StringLength[lab] <= 1, Bold, Italic], FontFamily -> "Arial", GrayLevel[0.15]], (p1 + p2)/2, off]};
legendItem[x_, col_, lab_] := {EdgeForm[GrayLevel[0.35]], FaceForm[col], Rectangle[{x, 0.3}, {x + 0.35, 0.6}],
   GrayLevel[0.1], Text[Style[lab, 12, FontFamily -> "Arial"], {x + 0.5, 0.45}, {-1, 0}]};
nodes = {
   node[{2, 5.8}, {3.5, 1.2}, {"Temptation", "mucus preferred to parasites", "eased by satiation"}, lvlCol[[1]]],
   node[{6.1, 5.8}, {3.5, 1.2}, {"Audience", "bystanders watching", "(image scoring)"}, lvlCol[[1]]],
   node[{10.2, 5.8}, {3.5, 1.2}, {"Scarcity", "clients per cleaner", "(value of one client)"}, lvlCol[[1]]],
   node[{2, 3.8}, {3.5, 1.5}, {"Client mix", "residents chase", "visitors switch cleaner", "predators retaliate"}, lvlCol[[2]]],
   node[{6.1, 3.8}, {3.5, 1.05}, {"Payoff gap for cheating", Row[{Subscript["\[Pi]", "cheat"], " \[Minus] ", Subscript["\[Pi]", "honest"]}]}, White],
   node[{6.1, 1.8}, {3.9, 1.3}, {"Colony moral make-up", "share cheating x (Levels 1-2)", "honest / cheat / tactful (Level 3)"}, lvlCol[[3]]],
   node[{10.2, 1.8}, {3.5, 1.3}, {"Client abundance N", "grows with honest cleaning", "falls with cheating"}, lvlCol[[4]]],
   node[{2, 1.8}, {3.5, 1.3}, {"Seasons", "yearly rhythm in temptation", "or in visitor inflow"}, lvlCol[[4]]]};
links = {
   link[{2.6, 5.2}, {4.55, 4.33}, "+"],
   link[{6.1, 5.2}, {6.1, 4.33}, "\[Minus]"],
   link[{9.6, 5.2}, {7.65, 4.33}, "\[Minus]"],
   link[{3.75, 3.8}, {4.35, 3.8}, "\[Minus]", {0, -1.3}],
   link[{6.1, 3.27}, {6.1, 2.45}, "+"],
   link[{8.05, 1.8}, {8.45, 1.8}, "\[Minus]", {0, -1.3}, True],
   link[{9.2, 2.45}, {7.4, 5.2}, "audience size", {-1.12, 0}, True],
   link[{11.15, 2.45}, {11.15, 5.2}, "clients per cleaner", {1.1, 0}, True],
   link[{2, 2.45}, {2, 3.05}, "\[PlusMinus]"]};
interventions = {ivCol, AbsoluteThickness[1.4], Arrowheads[0.017],
   Text[Style["Intervention B: transparency", 13, Italic, FontFamily -> "Arial"], {6.1, 7.15}],
   Text[Style["Intervention A: competition (cleaner density)", 13, Italic, FontFamily -> "Arial"], {10.2, 7.15}],
   Arrow[{{6.1, 6.95}, {6.1, 6.42}}], Arrow[{{10.2, 6.95}, {10.2, 6.42}}]};
legend = {legendItem[0.3, lvlCol[[1]], "Level 1: three forces"], legendItem[3.3, lvlCol[[2]], "Level 2: client mix"],
   legendItem[6.2, lvlCol[[3]], "Level 3: strategies"], legendItem[9.0, lvlCol[[4]], "Level 4: feedback, seasons"]};
diagram = Graphics[{nodes, links, interventions, legend}, PlotRange -> {{0, 12.2}, {0, 7.45}}, ImageSize -> 950, AspectRatio -> Automatic];
registerFig["fig01_systems_diagram", diagram]

(*@Section*)
(* 3. Level 1: one colony, three competing forces *)

(*@Text*)
(* State: x, the share of cleaners cheating. Clients per cleaner and the audience are fixed. Reduced model (payoffs divided by the largest reputation cost R, time in units t0 = 1/(kappa R), where kappa is the imitation rate per unit payoff): dx/ds = x (1 - x) [T(g) - lam(g) (1 - x) - A(beta)]. Temptation T(g) = T0/(1 + g) is eased by satiation, where g = c/c_s is clients per cleaner relative to the satiation scale. lam(g) = l0 rho/(rho + g) is the value of a client lost to an honest rival (scarcity: worth less when clients are plentiful), with rho = c_v/c_s; it costs a cheat only if honest rivals exist, hence the factor 1 - x. A(beta) is the chance that bystanders notice, with beta = b/K the audience relative to the noticing threshold K: gradual A = beta/2, or switch-like (Hill) A = beta^n/(1 + beta^n). The two forms agree at beta = 1. *)

(*@Subsection*)
(* 3.1 Model *)

(*@Input*)
p1 = <|"T0" -> 1.2, "l0" -> 0.6, "g" -> 1., "rho" -> 1., "beta" -> 1., "n" -> 3, "form" -> "switch"|>;
audA[p_] := If[p["form"] === "switch", p["beta"]^p["n"]/(1 + p["beta"]^p["n"]), p["beta"]/2];
tempT[p_] := p["T0"]/(1 + p["g"]);
lamL[p_] := p["l0"] p["rho"]/(p["rho"] + p["g"]);
gap1[p_][x_] := tempT[p] - lamL[p] (1 - x) - audA[p];
rhs1[p_][x_] := x (1 - x) gap1[p][x];
f1[p_] := Function[t, Function[{x}, {rhs1[p][x]}]];
xStar1[p_] := 1 - (tempT[p] - audA[p])/lamL[p];
(* thresholds: the honest colony x = 0 is stable while A > T - lam (collapse below), the corrupt colony x = 1 is stable while A < T (rescue above) *)
invA[form_, a_, n_: 3] := If[form === "switch", If[0 < a < 1, (a/(1 - a))^(1/n), If[a <= 0, 0., Infinity]], If[a > 0, 2 a, 0.]];
betaDown[p_] := invA[p["form"], tempT[p] - lamL[p], p["n"]];
betaUp[p_] := invA[p["form"], tempT[p], p["n"]];
{"T" -> tempT[p1], "lam" -> lamL[p1], "A(1)" -> audA[p1], "x*" -> xStar1[p1],
 "switch: collapse/rescue beta" -> {betaDown[p1], betaUp[p1]},
 "gradual: collapse/rescue beta" -> {betaDown[Append[p1, "form" -> "gradual"]], betaUp[Append[p1, "form" -> "gradual"]]}}

(*@Subsection*)
(* 3.2 Check: the reduced model reproduces the dimensional one *)

(*@Text*)
(* Dimensional version with illustrative units: kappa = 0.2 per day per unit payoff, R = 2, tau = 2.4, ell = 1.2 (payoff units), c = c_s = c_v = 2300 clients per cleaner per day, b = K = 2 bystanders, so t0 = 1/(kappa R) = 2.5 days. The reduced parameters are T0 = tau/R, l0 = ell/R, g = c/c_s, rho = c_v/c_s and beta = b/K. *)

(*@Input*)
dim1 = <|"kappa" -> 0.2, "R" -> 2., "tau" -> 2.4, "ell" -> 1.2, "c" -> 2300., "cs" -> 2300., "cv" -> 2300., "b" -> 2., "K" -> 2., "n" -> 3|>;
t0L1 = 1/(dim1["kappa"] dim1["R"]);
fDim1 = Function[t, Function[{x}, {dim1["kappa"] x (1 - x) (dim1["tau"]/(1 + dim1["c"]/dim1["cs"]) - dim1["ell"] (1 - x)/(1 + dim1["c"]/dim1["cv"]) - dim1["R"] (dim1["b"]/dim1["K"])^dim1["n"]/(1 + (dim1["b"]/dim1["K"])^dim1["n"]))}]];
pFromDim = <|"T0" -> dim1["tau"]/dim1["R"], "l0" -> dim1["ell"]/dim1["R"], "g" -> dim1["c"]/dim1["cs"], "rho" -> dim1["cv"]/dim1["cs"], "beta" -> dim1["b"]/dim1["K"], "n" -> dim1["n"], "form" -> "switch"|>;
xDim = First@ndSolve[fDim1, {0.6}, 200., PrecisionGoal -> 10, AccuracyGoal -> 10];
xRed = First@ndSolve[f1[pFromDim], {0.6}, 200./t0L1, PrecisionGoal -> 10, AccuracyGoal -> 10];
dimCheck = <|"t0 (days)" -> t0L1, "max |x_dim(t) - x_red(t/t0)|, t <= 200 days" -> Max@Table[Abs[xDim[t] - xRed[t/t0L1]], {t, 0., 200., 0.25}]|>

(*@Subsection*)
(* 3.3 Fixed points and stability, checked against simulation *)

(*@Text*)
(* For a one-variable model the Jacobian is the derivative of the right-hand side, f'(x) = (1 - 2x) gap(x) + x (1 - x) lam. At the pure colonies this is gap(0) and -gap(1); at the interior point xs it is xs (1 - xs) lam > 0, so the mixed colony is always unstable and acts as the tipping point between the two pure ones. Each prediction is checked twice: runs started 0.02 either side of each fixed point, and the growth rate of a small perturbation measured from a simulation. *)

(*@Input*)
eig1[p_, x0_] := Module[{y}, D[rhs1[p][y], y] /. y -> x0];
nearEnd[p_, x0_] := First[ndSolve[f1[p], {x0}, 300., PrecisionGoal -> 10, AccuracyGoal -> 10]][300.];
measuredRate[p_, xf_] := Module[{d = 10.^-5, sol, s1 = 2., s2 = 4.},
   sol = First@ndSolve[f1[p], {If[xf == 1., 1 - d, xf + d]}, s2, PrecisionGoal -> 12, AccuracyGoal -> 14];
   (Log[Abs[sol[s2] - xf]] - Log[Abs[sol[s1] - xf]])/(s2 - s1)];
fpTable1 = Table[<|"x fixed" -> xf, "eigenvalue f'(x)" -> eig1[p1, xf], "measured growth rate" -> measuredRate[p1, xf],
     "predicted" -> If[eig1[p1, xf] < 0, "stable", "unstable"],
     "end state from x - 0.02, x + 0.02" -> (nearEnd[p1, #] & /@ Clip[{xf - 0.02, xf + 0.02}, {10.^-6, 1 - 10.^-6}])|>,
   {xf, {0., xStar1[p1], 1.}}];
Dataset[fpTable1]

(*@Subsection*)
(* 3.4 Tipping points: quasi-static sweeps of the audience, up and then down *)

(*@Text*)
(* The audience beta is stepped by 0.01. Each run starts from the end state of the previous one, nudged 0.001 off a pure state (a few cleaners always try the other strategy), and runs to s = 3000. Sweeping up starts from a corrupt colony and sweeping down from an honest one; the jumps must land on the analytic thresholds. Both audience forms are swept with identical other parameters. *)

(*@Input*)
sweep1[p_, betas_List, x0_] := Module[{x = x0},
   Table[With[{q = Append[p, "beta" -> b]},
     x = First[ndSolve[f1[q], {Clip[x, {10.^-3, 1 - 10.^-3}]}, 3000., PrecisionGoal -> 10, AccuracyGoal -> 10]][3000.];
     {b, x}], {b, betas}]];
betaGrid = Range[0.3, 2.0, 0.01];
sw1 = Association@Table[form -> <|"up" -> sweep1[Append[p1, "form" -> form], betaGrid, 1.],
       "down" -> sweep1[Append[p1, "form" -> form], Reverse@betaGrid, 0.]|>, {form, {"switch", "gradual"}}];
jumpAt[l_, test_] := SelectFirst[l, test[#[[2]]] &, {Missing[], Missing[]}][[1]];
tipCheck1 = Table[<|"form" -> form,
     "rescue: analytic" -> betaUp[Append[p1, "form" -> form]], "rescue: sweep up" -> jumpAt[sw1[form, "up"], # < 0.5 &],
     "collapse: analytic" -> betaDown[Append[p1, "form" -> form]], "collapse: sweep down" -> jumpAt[sw1[form, "down"], # > 0.5 &]|>,
   {form, {"switch", "gradual"}}];
Dataset[tipCheck1]

(*@Subsection*)
(* 3.5 Where the two audience forms differ: high temptation *)

(*@Text*)
(* With the switch-like audience the chance of being noticed saturates at 1, so a corrupt colony can be rescued only if T < 1: temptation must be smaller than the full reputation cost. The gradual form has no ceiling. Check at T = 1.1 (T0 = 2.2), starting from a corrupt colony. *)

(*@Input*)
pHot = Append[p1, "T0" -> 2.2];
hotCheck1 = <|
   "switch, beta = 10: end state" -> nearEnd[Append[pHot, "beta" -> 10.], 0.999],
   "gradual, beta = 2.3: end state" -> nearEnd[Append[pHot, {"beta" -> 2.3, "form" -> "gradual"}], 0.999],
   "gradual rescue threshold" -> betaUp[Append[pHot, "form" -> "gradual"]]|>

(*@Subsection*)
(* 3.6 The removal experiment: fewer cleaners, busier cleaners *)

(*@Text*)
(* Removing about half the cleaners (Triki et al. 2022) roughly doubles clients per cleaner, g = 1 -> 2. Both c-dependent forces weaken: satiation lowers temptation, and plentiful clients lower the cost of losing one. The honest colony's collapse threshold moves by d(T - lam)/dg, whose sign depends on which force fades faster. *)

(*@Input*)
removal1 = <|"collapse beta before (g = 1)" -> betaDown[p1], "collapse beta after (g = 2)" -> betaDown[Append[p1, "g" -> 2.]],
   "rescue beta before" -> betaUp[p1], "rescue beta after" -> betaUp[Append[p1, "g" -> 2.]],
   "honest colony at beta = 1 after removal: end state" -> nearEnd[Append[p1, "g" -> 2.], 0.001],
   "d(T - lam)/dg at g = 1" -> (D[p1["T0"]/(1 + gg) - p1["l0"] p1["rho"]/(p1["rho"] + gg), gg] /. gg -> 1.)|>

(*@Subsection*)
(* 3.7 Cross-check with the course RKF45 solver *)

(*@Input*)
rkL1 = rkf45Solve[f1[p1], {0.6}, 60., 10.^-9];
ndL1 = First@ndSolve[f1[p1], {0.6}, 60., PrecisionGoal -> 10, AccuracyGoal -> 10];
rkCheck1 = <|"RKF45 1e-9 vs NDSolve 1e-10, max |dx|" -> Max@Abs[Cases[rkL1, {t_, {x_}, _} /; t <= 60. :> x - ndL1[t]]], "RKF45 steps" -> Length[rkL1] - 1|>

(*@Subsection*)
(* 3.8 Figure: the tug-of-war, time evolution, hysteresis and the transparency ceiling *)

(*@Input*)
l1Style = {Frame -> True, Axes -> False, FrameStyle -> Directive[GrayLevel[0.25], 13], LabelStyle -> Directive[GrayLevel[0.1], FontFamily -> "Arial", 13], ImageSize -> {340, 250}, AspectRatio -> Full, ImagePadding -> {{55, 10}, {45, 25}}};
xs1 = xStar1[p1];
l1a = Show[
   Plot[{tempT[p1], -audA[p1], -lamL[p1] (1 - x), gap1[p1][x]}, {x, 0, 1}, PlotRange -> {-0.75, 0.75},
    PlotStyle -> {Directive[cwCol["cheat"], AbsoluteThickness[1.6]], Directive[cwCol["tactful"], AbsoluteThickness[1.6]], Directive[cwCol["clients"], AbsoluteThickness[1.6]], Directive[Black, AbsoluteThickness[2.6]]},
    FrameLabel -> {"share cheating, x", "payoff gap (units of R)"}, PlotLabel -> "(a) Three forces at \[Beta] = 1", Evaluate[Sequence @@ l1Style]],
   Graphics[{Text[Style["temptation T", 12, FontFamily -> "Arial", cwCol["cheat"]], {0.5, tempT[p1] + 0.07}],
     Text[Style["audience \[Minus]A(\[Beta])", 12, FontFamily -> "Arial", cwCol["tactful"]], {0.5, -audA[p1] - 0.08}],
     Text[Style["scarcity \[Minus]\[Lambda](1\[Minus]x)", 12, FontFamily -> "Arial", cwCol["clients"]], {0.3, -lamL[p1] 0.7 - 0.1}],
     Text[Style["net gap \[CapitalDelta]\[Pi]", 12, Bold, FontFamily -> "Arial", Black], {0.82, gap1[p1][0.82] + 0.13}],
     GrayLevel[0.5], Dashing[{}], Line[{{0, 0}, {1, 0}}], AbsoluteThickness[2.2], Arrowheads[0.05],
     cwCol["honest"], Arrow[{{xs1 - 0.06, 0}, {0.1, 0}}], cwCol["cheat"], Arrow[{{xs1 + 0.05, 0}, {0.95, 0}}],
     PointSize[0.035], Black, Point[{{0, 0}, {1, 0}}], White, Point[{xs1, 0}], Black, AbsoluteThickness[1.3], Circle[{xs1, 0}, Offset[5]]}]];
x0List = {0.1, 0.3, 0.5, 0.6, 0.64, 0.7, 0.8, 0.95};
l1b = Show[
   Plot[Evaluate[Table[First[ndSolve[f1[p1], {x0}, 40., PrecisionGoal -> 10, AccuracyGoal -> 10]][s], {x0, x0List}]], {s, 0, 40}, PlotRange -> {0, 1},
    PlotStyle -> (Directive[If[# < xs1, cwCol["honest"], cwCol["cheat"]], AbsoluteThickness[1.6]] & /@ x0List),
    FrameLabel -> {"time, s (units of t\[ThinSpace]\:2080)", "share cheating, x"}, PlotLabel -> "(b) Two outcomes at \[Beta] = 1", Evaluate[Sequence @@ l1Style]],
   Graphics[{GrayLevel[0.4], Dashed, Line[{{0, xs1}, {40, xs1}}], Text[Style["tipping point x* = " <> ToString[NumberForm[xs1, 2]], 12, FontFamily -> "Arial"], {28, xs1 + 0.06}]}]];
sweepPts[form_, dir_] := sw1[form, dir];
l1c = Show[
   Plot[{If[betaDown[p1] < b < betaUp[p1], xStar1[Append[p1, "beta" -> b]], None]}, {b, 0.3, 2.0}, PlotStyle -> Directive[GrayLevel[0.3], Dashed, AbsoluteThickness[1.6]], PlotRange -> {{0.3, 2.0}, {-0.05, 1.05}}],
   Graphics[{AbsoluteThickness[2.6], cwCol["honest"], Line[{{betaDown[p1], 0}, {2.0, 0}}], cwCol["cheat"], Line[{{0.3, 1}, {betaUp[p1], 1}}],
     GrayLevel[0.5], AbsoluteThickness[1.6], Dashed, Line[{{0.3, 0}, {betaDown[p1], 0}}], Line[{{betaUp[p1], 1}, {2.0, 1}}], Dashing[{}],
     Arrowheads[0.045], AbsoluteThickness[1.6], Black, Arrow[{{betaUp[p1], 0.93}, {betaUp[p1], 0.07}}], Arrow[{{betaDown[p1], 0.07}, {betaDown[p1], 0.93}}],
     Text[Style["rescue", 12, FontFamily -> "Arial", GrayLevel[0.1]], {betaUp[p1] + 0.04, 0.5}, {-1, 0}], Text[Style["collapse", 12, FontFamily -> "Arial", GrayLevel[0.1]], {betaDown[p1] - 0.04, 0.5}, {1, 0}]}],
   ListPlot[{sweepPts["switch", "up"][[1 ;; -1 ;; 4]], sweepPts["switch", "down"][[1 ;; -1 ;; 4]]}, PlotMarkers -> {{"\[EmptyUpTriangle]", 11}, {"\[EmptyDownTriangle]", 11}}, PlotStyle -> {cwCol["tactful"], cwCol["clients"]}],
   Frame -> True, FrameLabel -> {"audience \[Beta] = b/K", "share cheating, x"}, PlotLabel -> "(c) Hysteresis (switch-like audience)", Evaluate[Sequence @@ l1Style],
   Epilog -> {Inset[LineLegend[{cwCol["tactful"], cwCol["clients"]}, {"sweep up", "sweep down"}, LegendMarkers -> {{"\[EmptyUpTriangle]", 11}, {"\[EmptyDownTriangle]", 11}}, LabelStyle -> Directive[FontFamily -> "Arial", 11, GrayLevel[0.1]], LegendMarkerSize -> {14, 10}], Scaled[{0.8, 0.62}]]}];
thrPlot[form_, which_, Tv_] := With[{q = Append[p1, {"form" -> form}]},
   With[{a = If[which === "up", Tv, Tv - lamL[q]]}, If[form === "switch", If[0 < a < 1, (a/(1 - a))^(1/3), None], If[a > 0, 2 a, None]]]];
l1d = Show[
   Plot[{thrPlot["switch", "up", Tv], thrPlot["switch", "down", Tv], thrPlot["gradual", "up", Tv], thrPlot["gradual", "down", Tv]}, {Tv, 0, 1.6},
    PlotRange -> {{0, 1.6}, {0, 3.2}}, PlotPoints -> 200, Exclusions -> None,
    PlotStyle -> {Directive[cwCol["cheat"], AbsoluteThickness[2.2]], Directive[cwCol["honest"], AbsoluteThickness[2.2]], Directive[cwCol["cheat"], Dashed, AbsoluteThickness[1.6]], Directive[cwCol["honest"], Dashed, AbsoluteThickness[1.6]]},
    PlotLegends -> Placed[LineLegend[{"rescue, switch-like", "collapse, switch-like", "rescue, gradual", "collapse, gradual"}, LabelStyle -> Directive[FontFamily -> "Arial", 11, GrayLevel[0.1]], LegendMarkerSize -> {18, 10}], {0.28, 0.78}],
    FrameLabel -> {"temptation after satiation, T", "audience \[Beta] at threshold"}, PlotLabel -> "(d) The transparency ceiling", Evaluate[Sequence @@ l1Style]],
   Graphics[{GrayLevel[0.5], Dotted, Line[{{1, 0}, {1, 3.2}}], Line[{{tempT[p1], 0}, {tempT[p1], 3.2}}],
     Text[Style["baseline", 11, FontFamily -> "Arial", GrayLevel[0.35]], {tempT[p1] + 0.02, 0.12}, {-1, 0}],
     Text[Style["T = 1", 11, FontFamily -> "Arial", GrayLevel[0.35]], {1.02, 0.12}, {-1, 0}]}]];
registerFig["fig03_level1", Grid[{{l1a, l1b}, {l1c, l1d}}, Spacings -> {1, 1}]]

(*@Subsection*)
(* 3.9 Interactive version *)

(*@Text*)
(* Move the sliders to see the three forces, the net payoff gap and the phase line change together. *)

(*@Input*)
Manipulate[
 With[{q = <|"T0" -> T0, "l0" -> l0, "g" -> g, "rho" -> 1., "beta" -> beta, "n" -> 3, "form" -> form|>},
  Plot[{tempT[q], -audA[q], -lamL[q] (1 - x), gap1[q][x]}, {x, 0, 1}, PlotRange -> {-1.2, 1.2},
   PlotStyle -> {cwCol["cheat"], cwCol["tactful"], cwCol["clients"], Directive[Black, Thick]},
   PlotLegends -> {"temptation", "-audience", "-scarcity", "net gap"}, FrameLabel -> {"share cheating x", "payoff gap"}, Evaluate[Sequence @@ cwStyle]]],
 {{T0, 1.2, "temptation T0"}, 0, 3}, {{l0, 0.6, "client value l0"}, 0, 2}, {{g, 1., "clients per cleaner g"}, 0.1, 4},
 {{beta, 1., "audience beta"}, 0, 3}, {{form, "switch", "audience form"}, {"switch", "gradual"}}]

(*@Section*)
(* 4. Level 2: who the customer is *)

(*@Text*)
(* Clients now come in three kinds with shares r (residents), v (visitors) and p (predators), r + v + p = 1. Residents chase a cheat (cost P) and predators may retaliate (danger D) whatever the other cleaners do. A visitor's sanction is to switch to a rival, which costs the cheat only if an honest rival exists, so the visitor term keeps the factor 1 - x from Level 1. Payoff gap: gap2(x) = T - r P - v lam (1 - x) - p D - A(beta). Level 1 is the all-visitor case r = p = 0. P is set equal to lam at baseline, so a resident and a visitor cost a cheat the same in an honest colony and the comparison isolates the one difference between them: whether the sanction depends on the rivals. *)

(*@Subsection*)
(* 4.1 Model *)

(*@Input*)
p2 = Join[p1, <|"P" -> 0.3, "D" -> 1.0, "r" -> 0., "v" -> 1., "p" -> 0.|>];
withMix[p_, {r_, v_, p3_}] := Join[p, <|"r" -> r, "v" -> v, "p" -> p3|>];
tEff[p_] := tempT[p] - p["r"] p["P"] - p["p"] p["D"]; (* temptation net of the unconditional sanctions *)
gap2[p_][x_] := tEff[p] - p["v"] lamL[p] (1 - x) - audA[p];
rhs2[p_][x_] := x (1 - x) gap2[p][x];
f2[p_] := Function[t, Function[{x}, {rhs2[p][x]}]];
(* honest colony stable while A > tEff - v lam; corrupt colony stable while A < tEff *)
betaDown2[p_] := invA[p["form"], tEff[p] - p["v"] lamL[p], p["n"]];
betaUp2[p_] := invA[p["form"], tEff[p], p["n"]];
class2[p_] := Which[audA[p] > tEff[p], "honest", audA[p] < tEff[p] - p["v"] lamL[p], "corrupt", True, "bistable"];
(* Level 2 reduces to Level 1 for an all-visitor clientele *)
reduceCheck2 = Max@Table[Abs[gap2[withMix[p2, {0, 1, 0}]][x] - gap1[p1][x]], {x, 0, 1, 0.01}]

(*@Subsection*)
(* 4.2 Checks: valid client shares and non-negative rates *)

(*@Input*)
mixGrid[k_] := Flatten[Table[{i, j, k - i - j}/k, {i, 0, k}, {j, 0, k - i}], 1];
sanity2 = With[{g = N@mixGrid[100]}, <|"grid points" -> Length[g], "max |r + v + p - 1|" -> Max@Abs[Total /@ g - 1], "min share" -> Min[g],
    "all of T, lam, P, D, A >= 0" -> And @@ Thread[{tempT[p2], lamL[p2], p2["P"], p2["D"], audA[p2]} >= 0]|>]

(*@Subsection*)
(* 4.3 Which customer mix keeps a business honest: analytic map checked by simulation *)

(*@Text*)
(* On a grid of client mixes (step 0.05, 231 mixes) and at two audience levels, each mix is run from a nearly honest (x = 0.001) and a nearly corrupt (x = 0.999) start to s = 5000, and the outcome (honest only, bistable, corrupt only) is compared with the analytic classification. *)

(*@Input*)
simClass2[q_] := With[{e = First[ndSolve[f2[q], {#}, 5000., PrecisionGoal -> 10, AccuracyGoal -> 10]][5000.] & /@ {0.001, 0.999}},
   Which[Max[e] < 0.5, "honest", Min[e] > 0.5, "corrupt", e[[1]] < 0.5 && e[[2]] > 0.5, "bistable", True, "other"]];
mapCheck2 = Table[With[{g = N@mixGrid[20]},
     Module[{an = class2[withMix[Append[p2, "beta" -> b], #]] & /@ g, sim = simClass2[withMix[Append[p2, "beta" -> b], #]] & /@ g},
      <|"beta" -> b, "mixes" -> Length[g], "agree" -> Count[Transpose[{an, sim}], {a_, a_}], "counts" -> Counts[sim],
       "disagree at (r, v, p): analytic, simulated" -> Select[Transpose[{g, an, sim}], #[[2]] =!= #[[3]] &]|>]], {b, {0.6, 1.}}];
Dataset[mapCheck2]

(*@Subsection*)
(* 4.4 From tourist trap to local cafe: thresholds as residents replace visitors *)

(*@Text*)
(* Predators fixed at p = 0.05; residents replace visitors, v = 0.95 - r. Unconditional sanctions (residents, predators) lower both thresholds by the same amount; the visitor term v lam sets the gap between them, which is the width of the hysteresis loop. Sweeps of the audience (up from corrupt, down from honest) at four mixes check the analytic thresholds. *)

(*@Input*)
lineMix[r_] := {r, 0.95 - r, 0.05};
sweep2[p_, betas_List, x0_] := Module[{x = x0},
   Table[With[{q = Append[p, "beta" -> b]},
     x = First[ndSolve[f2[q], {Clip[x, {10.^-3, 1 - 10.^-3}]}, 3000., PrecisionGoal -> 10, AccuracyGoal -> 10]][3000.]; {b, x}], {b, betas}]];
betaGrid2 = Range[0.2, 1.6, 0.01];
lineCheck2 = Table[With[{q = withMix[p2, lineMix[r]]},
     <|"r" -> r, "collapse: analytic" -> betaDown2[q], "collapse: sweep" -> jumpAt[sweep2[q, Reverse@betaGrid2, 0.], # > 0.5 &],
      "rescue: analytic" -> betaUp2[q], "rescue: sweep" -> jumpAt[sweep2[q, betaGrid2, 1.], # < 0.5 &]|>], {r, {0., 0.3, 0.6, 0.9}}];
Dataset[lineCheck2]

(*@Subsection*)
(* 4.5 Headline numbers *)

(*@Input*)
headline2 = <|
   "all visitors: collapse, rescue beta" -> {betaDown2[withMix[p2, {0, 1, 0}]], betaUp2[withMix[p2, {0, 1, 0}]]},
   "all residents: collapse, rescue beta" -> {betaDown2[withMix[p2, {1, 0, 0}]], betaUp2[withMix[p2, {1, 0, 0}]]},
   "predator share that rules out a locked-in corrupt colony at beta = 0.6" -> (tempT[p2] - lamL[p2] - audA[Append[p2, "beta" -> 0.6]])/(p2["D"] - lamL[p2]),
   "predator share that makes every colony honest at beta = 0.6, no residents" -> (tempT[p2] - audA[Append[p2, "beta" -> 0.6]])/p2["D"]|>

(*@Subsection*)
(* 4.6 Figure: the customer mix *)

(*@Input*)
triXY[{r_, v_, p_}] := {r + p/2, p Sqrt[3.]/2};
classCol = <|"honest" -> Lighter[cwCol["honest"], 0.45], "bistable" -> Lighter[cwCol["clients"], 0.55], "corrupt" -> Lighter[cwCol["cheat"], 0.45]|>;
ternary2[b_, lab_] := Module[{q = Append[p2, "beta" -> b], mixAt},
   mixAt[X_, Y_] := With[{pp = 2 Y/Sqrt[3.]}, {X - pp/2, 1 - (X - pp/2) - pp, pp}];
   Show[RegionPlot[
     Evaluate[Table[With[{m = mixAt[X, Y]}, Min[m] >= 0 && class2[withMix[q, m]] == c], {c, {"honest", "bistable", "corrupt"}}]],
     {X, 0, 1}, {Y, 0, Sqrt[3.]/2}, PlotPoints -> 90, MaxRecursion -> 3, BoundaryStyle -> None,
     PlotStyle -> Values[classCol], Frame -> False, Axes -> False],
    Graphics[{GrayLevel[0.3], AbsoluteThickness[1], Line[triXY /@ {{0, 1, 0}, {1, 0, 0}, {0, 0, 1}, {0, 1, 0}}],
      Black, Text[Style["visitors", 12, FontFamily -> "Arial"], triXY[{0, 1, 0}], {0, 1.8}],
      Text[Style["residents", 12, FontFamily -> "Arial"], triXY[{1, 0, 0}], {0, 1.8}],
      Text[Style["predators", 12, FontFamily -> "Arial"], triXY[{0, 0, 1}], {0, -1.4}],
      Text[Style[lab, 13, FontFamily -> "Arial"], {0.5, 1.03}]}],
    PlotRange -> {{-0.15, 1.15}, {-0.12, 1.08}}, AspectRatio -> Automatic, ImageSize -> 300]];
legend2 = SwatchLegend[Values[classCol], {"honest only", "both possible (hysteresis)", "corrupt only"}, LabelStyle -> Directive[FontFamily -> "Arial", 12, GrayLevel[0.1]], LegendLayout -> "Row"];
l2c = Show[
   Plot[{betaUp2[withMix[p2, lineMix[r]]], betaDown2[withMix[p2, lineMix[r]]]}, {r, 0, 0.95}, PlotRange -> {{0, 0.95}, {0.3, 1.3}},
    PlotStyle -> {Directive[cwCol["cheat"], AbsoluteThickness[2.2]], Directive[cwCol["honest"], AbsoluteThickness[2.2]]},
    Filling -> {1 -> {2}}, FillingStyle -> Lighter[cwCol["clients"], 0.6],
    FrameLabel -> {"resident share r (visitors 0.95 \[Minus] r, predators 0.05)", "audience \[Beta] at threshold"},
    PlotLabel -> "(c) From tourist trap to local caf\[EAcute]", Frame -> True, Axes -> False],
   ListPlot[{{#r, #["rescue: sweep"]} & /@ lineCheck2, {#r, #["collapse: sweep"]} & /@ lineCheck2},
    PlotMarkers -> {{"\[EmptyDownTriangle]", 12}, {"\[EmptyUpTriangle]", 12}}, PlotStyle -> {Black, Black}],
   Graphics[{Text[Style["rescue (from corrupt)", 12, FontFamily -> "Arial", cwCol["cheat"]], {0.05, 1.16}, {-1, 0}],
     Text[Style["collapse (from honest)", 12, FontFamily -> "Arial", cwCol["honest"]], {0.05, 0.55}, {-1, 0}],
     Text[Style["hysteresis", 12, Italic, FontFamily -> "Arial", GrayLevel[0.3]], {0.12, 0.8}, {-1, 0}]}],
   Frame -> True, FrameStyle -> Directive[GrayLevel[0.25], 13], LabelStyle -> Directive[GrayLevel[0.1], FontFamily -> "Arial", 13],
   ImageSize -> {640, 205}, AspectRatio -> Full, ImagePadding -> {{55, 10}, {45, 25}}];
registerFig["fig04_level2", Grid[{{ternary2[0.6, "(a) poorly watched, \[Beta] = 0.6"], ternary2[1., "(b) baseline, \[Beta] = 1"]}, {legend2, SpanFromLeft}, {l2c, SpanFromLeft}}, Spacings -> {2, 1}]]

(*@Section*)
(* 5. Level 3: three business strategies *)

(*@Text*)
(* Shares h (always honest), c (always cheat) and s (tactful), h + c + s = 1. A tactful cleaner follows the documented pattern: honest when the interaction is watched (probability A) or the client is a predator, and cheating otherwise; it pays a small cost kappa for monitoring. Payoffs relative to an honest cleaner: pi_C = T - r P - p D - A - v lam W and pi_S = (1 - A)[(r + v) T - r P - v lam W] - kappa, where W = h + A s is the chance that a bitten visitor finds honest service elsewhere (tactful rivals serve it honestly only when watched). Client mix for Levels 3 and 4: r = 0.45, v = 0.5, p = 0.05 (assumed). *)

(*@Subsection*)
(* 5.1 Model *)

(*@Input*)
p3 = Join[p2, <|"r" -> 0.45, "v" -> 0.5, "p" -> 0.05, "kappa" -> 0.05|>];
alpha3[q_] := With[{a = audA[q], T = tempT[q]}, {0., T - q["r"] q["P"] - q["p"] q["D"] - a, (1 - a) ((q["r"] + q["v"]) T - q["r"] q["P"]) - q["kappa"]}];
beta3[q_] := With[{a = audA[q]}, {0., -q["v"] lamL[q], -(1 - a) q["v"] lamL[q]}];
pay3[q_][{h_, c_, s_}] := alpha3[q] + beta3[q] (h + audA[q] s);
rhs3[q_][x_List] := With[{pi = pay3[q][x]}, x (pi - x . pi)];
f3[q_] := Function[t, Function[{h, c, s}, rhs3[q][{h, c, s}]]];
run3[q_, x0_, tEnd_, opts___] := ndSolve[f3[q], x0, tEnd, opts];
cheatRate3[q_, {h_, c_, s_}] := c + s (1 - audA[q]) (1 - q["p"]); (* share of interactions in which the client is bitten *)
reduceCheck3 = Max@Table[Abs[rhs3[p3][{1 - x, x, 0}][[2]] - rhs2[p3][x]], {x, 0, 1, 0.01}]

(*@Subsection*)
(* 5.2 No interior equilibrium, so no cycles *)

(*@Text*)
(* Every payoff is affine in the single number W. The vector c = (-A, -(1 - A), 1) is orthogonal both to (1, 1, 1) and to the W-coefficients, so V = c . log x = log[s/(h^A c^(1 - A))] obeys dV/dt = c . alpha, a constant: (1 - A)[A + p (D - T)] - kappa. V therefore drifts at a fixed rate, which is impossible on a closed orbit or at an interior rest point: cycles of morality cannot occur in this model, and every orbit approaches the edge of the triangle (Hofbauer and Sigmund 1998). Checks: the slope of V(t) in simulations from 40 random starts, with NDSolve and with the course RKF45 at two tolerances 1000x apart; the shares stay valid along every run. *)

(*@Input*)
cvec3[q_] := {-audA[q], -(1 - audA[q]), 1};
drift3[q_] := (1 - audA[q]) (audA[q] + q["p"] (q["D"] - tempT[q])) - q["kappa"];
V3[q_][x_] := cvec3[q] . Log[x];
SeedRandom[3];
starts3 = Normalize[#, Total] & /@ RandomReal[{0.02, 1}, {40, 3}];
sims3 = Table[With[{sol = run3[p3, x0, 400., PrecisionGoal -> 10, AccuracyGoal -> 10], ts = Subdivide[0., 400., 2000]},
    {Through[sol[400.]], Max@Abs[Total[Through[sol[#]]] - 1 & /@ ts], Min[Through[sol[#]] & /@ ts],
     LinearModelFit[Table[{t, V3[p3][Through[sol[t]]]}, {t, 0., 20., 0.5}], tt, tt]["BestFitParameters"][[2]]}], {x0, starts3}];
rkV3 = Table[With[{tr = rkf45Solve[f3[p3], {0.6, 0.3, 0.1}, 30., tol]},
    {tol, Length[tr] - 1, LinearModelFit[{#[[1]], V3[p3][#[[2]]]} & /@ tr, tt, tt]["BestFitParameters"][[2]]}], {tol, {10.^-6, 10.^-9}}];
noCycle3 = <|"c . alpha" -> cvec3[p3] . alpha3[p3], "c . beta" -> cvec3[p3] . beta3[p3], "predicted dV/dt" -> drift3[p3],
   "NDSolve: dV/dt over 40 starts (min, max)" -> MinMax[sims3[[All, 4]]], "RKF45 {tol, steps, dV/dt}" -> rkV3,
   "max |h + c + s - 1|" -> Max[sims3[[All, 2]]], "min share" -> Min[sims3[[All, 3]]], "end states" -> Tally[Round[sims3[[All, 1]], 0.001]]|>

(*@Subsection*)
(* 5.3 Vertices: stability from the Jacobian, checked by simulation *)

(*@Text*)
(* At a vertex of the replicator triangle the Jacobian's eigenvalues are the invasion payoffs pi_j - pi_i of the two absent strategies. A vertex is stable when both are negative. The analytic list of stable vertices is compared with long runs from four starts (near each vertex and the centre) at 45 points of the (audience, monitoring cost) plane. *)

(*@Input*)
vertEig3[q_] := Table[With[{pi = pay3[q][UnitVector[3, i]]}, Delete[pi - pi[[i]], i]], {i, 3}];
stableVerts3[q_] := Pick[{"H", "C", "S"}, Max /@ vertEig3[q], _?Negative];
vertexTable3 = AssociationThread[{"honest vertex", "cheat vertex", "tactful vertex"}, vertEig3[p3]];
thr3 = <|
   "cheat vertex loses stability (S invades C)" -> b /. FindRoot[vertEig3[Append[p3, "beta" -> b]][[2, 2]], {b, 0.38}],
   "tactful vertex stable against cheats from" -> b /. FindRoot[vertEig3[Append[p3, "beta" -> b]][[3, 2]], {b, 0.38}],
   "honest vertex stable from" -> b /. FindRoot[vertEig3[Append[p3, "beta" -> b]][[1, 2]], {b, 1.7}],
   "tactful vertex loses stability (H invades S)" -> b /. FindRoot[vertEig3[Append[p3, "beta" -> b]][[3, 1]], {b, 1.7}],
   "Level 2 at this mix: collapse, rescue" -> {betaDown2[p3], betaUp2[p3]}|>;
SeedRandom[7];
probe3 = Join[Transpose[{RandomReal[{0.1, 2.6}, 40], RandomReal[{0., 0.15}, 40]}], {{1.7, 0.05}, {0.382, 0.05}, {1., 0.05}, {2., 0.05}, {0.3, 0.05}}];
vtxStarts = {{0.96, 0.02, 0.02}, {0.02, 0.96, 0.02}, {0.02, 0.02, 0.96}, {1/3, 1/3, 1/3}};
endVertex[x_] := Which[x[[1]] > 0.99, "H", x[[2]] > 0.99, "C", x[[3]] > 0.99, "S", True, "mixed"];
mapSim3 = Table[With[{q = Join[p3, <|"beta" -> pt[[1]], "kappa" -> pt[[2]]|>]},
    {pt, Sort@stableVerts3[q], Sort@DeleteDuplicates[endVertex[Through[run3[q, #, 3.*10^6, PrecisionGoal -> 10, AccuracyGoal -> 10, MaxSteps -> Infinity][3.*10^6]]] & /@ vtxStarts]}],
   {pt, probe3}];
{vertexTable3, thr3, "map check: agree" -> Count[mapSim3, {_, a_, a_}], "of" -> Length[mapSim3]}

(*@Subsection*)
(* 5.4 Audience sweeps, up from a corrupt colony and down from an honest one *)

(*@Input*)
nudge3[x_] := (x + 0.001)/1.003;
sweep3[q_, betas_, x0_] := Module[{x = x0}, Table[With[{qq = Append[q, "beta" -> b]},
     x = Through[run3[qq, nudge3[x], 4000., PrecisionGoal -> 10, AccuracyGoal -> 10][4000.]]; {b, x}], {b, betas}]];
betaGrid3 = Range[0.2, 2.6, 0.02];
sw3up = sweep3[p3, betaGrid3, {0., 1., 0.}];
sw3down = sweep3[p3, Reverse@betaGrid3, {1., 0., 0.}];
sweepSummary3 = <|"up" -> ({#[[1, 1]], #[[-1, 1]], Round[#[[1, 2]], 0.01]} & /@ SplitBy[sw3up, Round[#[[2]], 0.01] &]),
   "down" -> ({#[[1, 1]], #[[-1, 1]], Round[#[[1, 2]], 0.01]} & /@ SplitBy[sw3down, Round[#[[2]], 0.01] &])|>

(*@Subsection*)
(* 5.5 Figure: strategies on the triangle, transparency and the regime map *)

(*@Input*)
hcsXY[{h_, c_, s_}] := {c + s/2, s Sqrt[3.]/2};
l3a = Module[{q = p3, trajStarts, trajs},
   trajStarts = {{0.9, 0.08, 0.02}, {0.6, 0.38, 0.02}, {0.3, 0.68, 0.02}, {0.08, 0.9, 0.02}, {0.95, 0.03, 0.02}, {0.5, 0.48, 0.02}, {0.15, 0.83, 0.02}, {0.7, 0.2, 0.1}, {0.2, 0.6, 0.2}, {0.45, 0.45, 0.1}};
   trajs = Table[With[{sol = run3[q, x0, 60., PrecisionGoal -> 10, AccuracyGoal -> 10]}, Table[hcsXY[Through[sol[t]]], {t, 0., 60., 0.2}]], {x0, trajStarts}];
   Graphics[{GrayLevel[0.3], AbsoluteThickness[1], Line[hcsXY /@ {{1, 0, 0}, {0, 1, 0}, {0, 0, 1}, {1, 0, 0}}],
     cwCol["tactful"], AbsoluteThickness[1.4], Arrowheads[{{0.03, 0.45}}], Arrow /@ trajs,
     EdgeForm[Black], FaceForm[White], Disk[hcsXY[{1, 0, 0}], 0.025], Disk[hcsXY[{0, 1, 0}], 0.025], FaceForm[Black], Disk[hcsXY[{0, 0, 1}], 0.025],
     Black, Text[Style["honest", 12, FontFamily -> "Arial", cwCol["honest"]], hcsXY[{1, 0, 0}], {0, 1.9}],
     Text[Style["cheat", 12, FontFamily -> "Arial", cwCol["cheat"]], hcsXY[{0, 1, 0}], {0, 1.9}],
     Text[Style["tactful", 12, FontFamily -> "Arial", cwCol["tactful"]], hcsXY[{0, 0, 1}], {0, -1.6}],
     Text[Style["(a) Baseline, \[Beta] = 1", 13, FontFamily -> "Arial"], {0.5, 1.06}]},
    PlotRange -> {{-0.12, 1.12}, {-0.12, 1.1}}, AspectRatio -> Automatic, ImageSize -> 300]];
regCol3 = <|"C" -> Lighter[cwCol["cheat"], 0.45], "C+S" -> Lighter[Blend[{cwCol["cheat"], cwCol["tactful"]}], 0.45], "S" -> Lighter[cwCol["tactful"], 0.5],
   "H+S" -> Lighter[Blend[{cwCol["honest"], cwCol["tactful"]}], 0.45], "H" -> Lighter[cwCol["honest"], 0.45]|>;
regOf3[b_?NumericQ, k_?NumericQ] := StringRiffle[Sort[stableVerts3[Join[p3, <|"beta" -> b, "kappa" -> k|>]]], "+"];
regGrid3 = Table[regOf3[b, k], {k, 0., 0.15, 0.0005}, {b, 0.1, 2.6, 0.005}];
l3b = Show[Graphics[Raster[Map[List @@ ColorConvert[regCol3[#], "RGB"] &, regGrid3, {2}], {{0.1, 0.}, {2.6, 0.15}}],
     Frame -> True, FrameLabel -> {"audience \[Beta]", "monitoring cost \[Kappa]"}, PlotLabel -> "(b) Which business model wins",
     FrameStyle -> Directive[GrayLevel[0.25], 13], LabelStyle -> Directive[GrayLevel[0.1], FontFamily -> "Arial", 13], PlotRange -> {{0.1, 2.6}, {0., 0.15}},
     ImageSize -> {330, 280}, AspectRatio -> Full, ImagePadding -> {{60, 10}, {45, 25}}],
    Graphics[{Black, PointSize[0.025], Point[{1., 0.05}], Text[Style["baseline", 11, FontFamily -> "Arial"], {1.05, 0.05}, {-1, -1}],
      Text[Style["cheat", 12, FontFamily -> "Arial", GrayLevel[0.1]], {0.33, 0.125}], Text[Style["tactful", 12, FontFamily -> "Arial", GrayLevel[0.1]], {1.0, 0.02}],
      Text[Style["honest", 12, FontFamily -> "Arial", GrayLevel[0.1]], {2.2, 0.09}]}]];
regShare3 = Counts[Flatten[regGrid3]];
rateL2[b_] := If[b > betaDown2[p3], 0., 1.];
l3c = Show[
   Plot[{cheatRate3[Append[p3, "beta" -> b], {0, 0, 1}]}, {b, thr3[[1]], thr3[[4]]}, PlotRange -> {{0.2, 2.6}, {-0.04, 1.04}}, PlotStyle -> Directive[cwCol["tactful"], AbsoluteThickness[2.4]],
    Frame -> True, Axes -> False, FrameLabel -> {"audience \[Beta]", "share of clients bitten"}, PlotLabel -> "(c) Transparency with and without the tactful option",
    FrameStyle -> Directive[GrayLevel[0.25], 13], LabelStyle -> Directive[GrayLevel[0.1], FontFamily -> "Arial", 13], ImageSize -> {660, 230}, AspectRatio -> Full, ImagePadding -> {{60, 10}, {45, 25}}],
   Graphics[{cwCol["cheat"], AbsoluteThickness[2.4], Line[{{0.2, 1}, {thr3[[1]], 1}}], cwCol["honest"], Line[{{thr3[[3]], 0}, {2.6, 0}}],
     GrayLevel[0.45], AbsoluteThickness[1.6], Dashed, Line[{{0.2, 1.0}, {betaDown2[p3], 1.0}, {betaDown2[p3], 0.0}, {thr3[[3]], 0.}}],
     Dashing[{}], Text[Style["Level 2 (no tactful option), from an honest start", 11, FontFamily -> "Arial", GrayLevel[0.35]], {0.78, 0.08}, {-1, 0}],
     Text[Style["tactful colony: bites only when unwatched", 11, FontFamily -> "Arial", cwCol["tactful"]], {1.05, 0.62}, {-1, 0}]}],
   ListPlot[{{#[[1]], cheatRate3[Append[p3, "beta" -> #[[1]]], #[[2]]]} & /@ sw3up[[1 ;; -1 ;; 3]], {#[[1]], cheatRate3[Append[p3, "beta" -> #[[1]]], #[[2]]]} & /@ sw3down[[1 ;; -1 ;; 3]]},
    PlotMarkers -> {{"\[EmptyUpTriangle]", 10}, {"\[EmptyDownTriangle]", 10}}, PlotStyle -> {Black, Black}]];
registerFig["fig05_level3", Grid[{{l3a, l3b}, {l3c, SpanFromLeft}}, Spacings -> {2, 1}]]

(*@Section*)
(* 6. Level 4: behaviour reshapes the reef, plus seasons *)

(*@Text*)
(* Client abundance N (fraction of the reef's capacity) now changes. Clients grow logistically towards a capacity that falls with the share of clients bitten: dN/ds = epsN N (1 - N/K), K = 1 - delta bite, bite = c + s (1 - A)(1 - p). delta = 0.37 because reefs kept free of cleaners held 37% fewer resident fish (Waldie et al. 2011); a colony that bites every client is assumed to be no better than none. epsN = 1/146: clients renew about once a year, a year being 146 strategy-switching times (t0 = 2.5 days). The colony in turn feels N: the audience is beta0 N (beta0, the audience on a full reef, is the transparency setting) and clients per cleaner are gamma0 N. A tiny strategy-trial rate mu = 1e-4 keeps every strategy present at a trace level, so that runs over many seasons stay well posed. Seasons (assumed, see report): temptation T0 (1 + eps sin(2 pi s/year)), with 0 <= eps < 1 so that it stays non-negative. *)

(*@Subsection*)
(* 6.1 Model *)

(*@Input*)
p4 = Join[p3, <|"beta0" -> 1., "gamma0" -> 1., "epsN" -> 1/146., "delta" -> 0.37, "mu" -> 10.^-4, "eps" -> 0., "year" -> 146.|>];
qAt[q_, n_, t_] := Join[q, <|"beta" -> q["beta0"] n, "g" -> q["gamma0"] n, "T0" -> q["T0"] (1 + q["eps"] Sin[2 Pi t/q["year"]])|>];
rhs4[q_][t_, {h_, c_, s_, n_}] := With[{qq = qAt[q, n, t]},
   Append[rhs3[qq][{h, c, s}] + q["mu"] (1/3 - {h, c, s}), q["epsN"] n (1 - n/(1 - q["delta"] cheatRate3[qq, {h, c, s}]))]];
f4[q_] := Function[t, Function[{h, c, s, n}, rhs4[q][t, {h, c, s, n}]]];
run4[q_, x0_, tEnd_, opts___] := ndSolve[f4[q], x0, tEnd, opts];
domin[x_] := {"H", "C", "S"}[[Ordering[Most[x], -1][[1]]]];
startsFor = <|"H" -> {0.999, 0.0005, 0.0005, 1.}, "S" -> {0.0005, 0.0005, 0.999, 0.8}, "C" -> {0.0005, 0.999, 0.0005, 0.63}|>;

(*@Subsection*)
(* 6.2 The three possible reefs and their stability *)

(*@Text*)
(* With mu -> 0 the reef settles on a pure colony with N at its matching capacity: honest (N = 1), corrupt (N = 1 - delta) or tactful (N solving N = K(N)). The Jacobian is block-triangular there (absent strategies feel N only through their own share, which is zero), so its eigenvalues are the two invasion payoffs evaluated at that N plus the client eigenvalue epsN (-1 + N K'(N)/K). Thresholds in beta0 follow from where an eigenvalue crosses zero. *)

(*@Input*)
qN[q_, n_] := Join[q, <|"beta" -> q["beta0"] n, "g" -> q["gamma0"] n|>];
capS[q_, n_] := 1 - q["delta"] cheatRate3[qN[q, n], {0, 0, 1}];
nS[q_] := n /. FindRoot[n == capS[q, n], {n, 0.8, 0.5, 1.}];
nOf[q_, v_] := Switch[v, "H", 1., "C", 1 - q["delta"], "S", nS[q]];
nEig[q_, v_] := If[v === "S", With[{n0 = nS[q]}, q["epsN"] (-1 + n0 (D[capS[q, n], n] /. n -> n0)/capS[q, n0])], -q["epsN"]];
reefEig[q_, v_] := With[{i = Position[{"H", "C", "S"}, v][[1, 1]]}, Append[vertEig3[qN[q, nOf[q, v]]][[i]], nEig[q, v]]];
reefEigK[v_, k_, b_?NumericQ] := reefEig[Append[p4, "beta0" -> b], v][[k]];
thrFind[v_, k_, g_] := b /. FindRoot[reefEigK[v, k, b], {b, g}];
thr4 = <|"honest reef stable above" -> thrFind["H", 2, 1.7],
   "tactful reef stable from (cheats invade below)" -> thrFind["S", 2, 0.5], "tactful reef stable up to (honest invade above)" -> thrFind["S", 1, 1.9],
   "corrupt reef stable up to (tactful invade above)" -> thrFind["C", 2, 0.6]|>;
(* check the client eigenvalue of the tactful reef against the numerical Jacobian of the full model and a measured decay rate, at beta0 = 1 *)
eigCheck4 = Module[{q = p4, c, s, n, sol, eq, jac, run, n0},
   sol = FindRoot[Rest[rhs4[q][0., {1 - c - s, c, s, n}]] == 0, {{c, 0.0003}, {s, 0.9996}, {n, 0.754}}];
   eq = {c, s, n} /. sol; jac = D[Rest[rhs4[q][0., {1 - c - s, c, s, n}]], {{c, s, n}}] /. sol;
   run = run4[q, {1 - eq[[1]] - eq[[2]], eq[[1]], eq[[2]], eq[[3]] + 0.01}, 600., PrecisionGoal -> 12, AccuracyGoal -> 14];
   <|"N on the tactful reef" -> {nS[q], eq[[3]]}, "client eigenvalue: analytic (mu = 0)" -> nEig[q, "S"],
    "slowest eigenvalue of the full Jacobian (mu = 1e-4)" -> Max[Re@Eigenvalues[jac]],
    "measured decay rate of a 0.01 nudge in N" -> LinearModelFit[Table[{t, Log[Abs[run[[4]][t] - eq[[3]]]]}, {t, 200., 600., 10.}], tt, tt]["BestFitParameters"][[2]]|>];
{thr4, eigCheck4}

(*@Subsection*)
(* 6.3 Hysteresis: transparency swept up from a corrupt reef and down from an honest one *)

(*@Input*)
sweep4[q_, betas_, x0_] := Module[{x = x0}, Table[With[{qq = Append[q, "beta0" -> b]},
     x = Through[run4[qq, x, 6000., PrecisionGoal -> 8, AccuracyGoal -> 10][6000.]]; {b, x}], {b, betas}]];
bGrid4 = Range[0.3, 2.3, 0.01];
sw4up = sweep4[p4, bGrid4, startsFor["C"]];
sw4down = sweep4[p4, Reverse@bGrid4, startsFor["H"]];
jumps4[sw_] := {#[[1, 1]], #[[-1, 1]], domin[#[[1, 2]]]} & /@ SplitBy[sw, domin[#[[2]]] &];
sweepCheck4 = <|"up: {from, to, reef}" -> jumps4[sw4up], "down: {from, to, reef}" -> jumps4[sw4down],
   "min share" -> Min[Join[sw4up, sw4down][[All, 2, 1 ;; 3]]], "max |h + c + s - 1|" -> Max@Abs[Total /@ Join[sw4up, sw4down][[All, 2, 1 ;; 3]] - 1],
   "Level 3 bistable bands for comparison" -> {{thr3[[2]], thr3[[1]]}, {thr3[[3]], thr3[[4]]}}|>

(*@Subsection*)
(* 6.4 Seasons and the chaos test *)

(*@Text*)
(* Two independent tests, both required before calling anything chaotic: (1) a once-a-year snapshot (stroboscopic map) after 80 years of transient, 30 years kept: one repeating point means a periodic, phase-locked rhythm, scattered points would suggest chaos; (2) the largest Lyapunov exponent from two trajectories 1e-7 apart, renormalised every year for 30 years. Scanned over forcing amplitudes eps = 0 to 0.95 at three transparencies (in both bistable windows, from both attractors, and at baseline). *)

(*@Input*)
strobe4[q_, x0_, nTrans_, nKeep_] := Module[{x = x0, out = {}, Y = q["year"]},
   Do[x = Through[run4[q, x, Y, PrecisionGoal -> 10, AccuracyGoal -> 12][Y]]; If[k > nTrans, AppendTo[out, x]], {k, nTrans + nKeep}]; out];
lyap4[q_, x0_, nTrans_, nYears_] := Module[{x = x0, y, d0 = 10.^-7, sum = 0., Y = q["year"], d},
   Do[x = Through[run4[q, x, Y, PrecisionGoal -> 12, AccuracyGoal -> 14][Y]], {nTrans}];
   y = x + d0 Normalize[{1., -0.5, -0.5, 1.}];
   Do[x = Through[run4[q, x, Y, PrecisionGoal -> 12, AccuracyGoal -> 14][Y]]; y = Through[run4[q, y, Y, PrecisionGoal -> 12, AccuracyGoal -> 14][Y]];
    d = Norm[y - x]; sum += Log[d/d0]; y = x + d0 (y - x)/d, {nYears}]; sum/nYears];
cases4 = {{0.68, "C"}, {0.68, "S"}, {1., "S"}, {1.77, "S"}, {1.77, "H"}};
epsGrid = Range[0., 0.95, 0.05];
chaosScan4 = Table[With[{q = Join[p4, <|"beta0" -> cs[[1]], "eps" -> e|>]},
    With[{st = strobe4[q, startsFor[cs[[2]]], 80, 30]},
     <|"beta0" -> cs[[1]], "start" -> cs[[2]], "eps" -> e, "strobe" -> st, "distinct" -> Length[DeleteDuplicates[st, Norm[#1 - #2] < 10.^-5 &]],
      "lyap" -> lyap4[q, startsFor[cs[[2]]], 60, 30]|>]], {cs, cases4}, {e, epsGrid}];
chaosSummary4 = <|"distinct yearly states (all cases, all eps)" -> Union[Flatten[chaosScan4][[All, "distinct"]]],
   "largest Lyapunov exponent per year: min, max" -> MinMax[Flatten[chaosScan4][[All, "lyap"]]],
   "end reef by case" -> (DeleteDuplicates[domin[Last[#strobe]] & /@ #] & /@ chaosScan4)|>

(*@Text*)
(* Seasons do shift the honest reef's threshold slightly: the lowest transparency at which an honest reef survives 400 years of forcing, found by bisection (9 halvings between 1.6 and 2.1). With eps = 0 this reproduces the unforced threshold, shifted up by about 0.02 by the trial rate mu. *)

(*@Input*)
honestSurvives[b_, e_] := Module[{q = Join[p4, <|"beta0" -> b, "eps" -> e|>], x = startsFor["H"]},
   Do[x = Through[run4[q, x, 20 q["year"], PrecisionGoal -> 8, AccuracyGoal -> 10][20 q["year"]]], {20}]; domin[x] === "H"];
bisectH[e_] := Module[{lo = 1.6, hi = 2.1, mid}, Do[mid = (lo + hi)/2; If[honestSurvives[mid, e], hi = mid, lo = mid], {9}]; (lo + hi)/2];
seasonThr4 = Table[{e, bisectH[e]}, {e, {0., 0.2, 0.4, 0.6, 0.8, 0.95}}]

(*@Subsection*)
(* 6.5 Figures: the two reefs, the hysteresis loop, and the seasons *)

(*@Input*)
l4Style = {Frame -> True, Axes -> False, FrameStyle -> Directive[GrayLevel[0.25], 13], LabelStyle -> Directive[GrayLevel[0.1], FontFamily -> "Arial", 13], AspectRatio -> Full, ImagePadding -> {{60, 12}, {45, 25}}};
reefCol = <|"H" -> cwCol["honest"], "C" -> cwCol["cheat"], "S" -> cwCol["tactful"]|>;
(* (a) slow-fast phase portrait at beta0 = 1.8 *)
qPP = Append[p4, "beta0" -> 1.8];
biteOn[v_, n_] := Switch[v, "H", 0., "C", 1., "S", cheatRate3[qN[qPP, n], {0, 0, 1}]];
stableAtN[v_, n_] := With[{i = Position[{"H", "C", "S"}, v][[1, 1]]}, Max[vertEig3[qN[qPP, n]][[i]]] < 0];
branch[v_] := Table[{n, biteOn[v, n], stableAtN[v, n]}, {n, 0.6, 1.0, 0.002}];
ppStarts = Flatten[Table[Append[comp, n0], {n0, {0.66, 0.8, 0.97}}, {comp, {{0.9, 0.05, 0.05}, {0.05, 0.9, 0.05}, {0.05, 0.05, 0.9}, {0.4, 0.3, 0.3}}}], 1];
ppTraj = Table[With[{sol = run4[qPP, x0, 3000., PrecisionGoal -> 8, AccuracyGoal -> 10]},
    Table[With[{x = Through[sol[t]]}, {x[[4]], cheatRate3[qN[qPP, x[[4]]], Most[x]]}], {t, Join[Range[0., 50., 0.25], Range[51., 3000., 5.]]}]], {x0, ppStarts}];
l4a = Show[
   Graphics[{GrayLevel[0.6], AbsoluteThickness[0.9], Arrowheads[{{0.022, 0.25}, {0.022, 0.7}}], Arrow /@ ppTraj,
     AbsoluteThickness[3], Table[{reefCol[v], Line /@ (Select[Split[branch[v], #1[[3]] == #2[[3]] &], #[[1, 3]] &][[All, All, 1 ;; 2]])}, {v, {"H", "C", "S"}}],
     AbsoluteThickness[1.4], Dashing[{0.012, 0.01}], Table[{reefCol[v], Line /@ (Select[Split[branch[v], #1[[3]] == #2[[3]] &], ! #[[1, 3]] &][[All, All, 1 ;; 2]])}, {v, {"H", "C", "S"}}],
     Black, AbsoluteThickness[1.6], Dashing[{0.004, 0.008}], Line[{{0.63, 1.}, {1., 0.}}],
     Dashing[{}], Black, AbsolutePointSize[11], Point[{{1., 0.}, {nS[qPP], biteOn["S", nS[qPP]]}, {0.63, 1.}}], White, AbsolutePointSize[7], Point[{0.63, 1.}],
     Text[Style["honest, healthy reef", 12, FontFamily -> "Arial", cwCol["honest"]], {0.995, -0.07}, {1, 0}],
     Text[Style["tactful, thinner reef", 12, FontFamily -> "Arial", cwCol["tactful"]], {0.79, 0.375}, {0, 0}],
     Text[Style["client nullcline", 11, Italic, FontFamily -> "Arial", GrayLevel[0.2]], {0.865, 0.42}, {-1, 0}]}],
   PlotRange -> {{0.6, 1.02}, {-0.11, 1.04}}, FrameLabel -> {"client abundance N", "share of clients bitten"}, PlotLabel -> "(a) Two possible reefs, \[Beta]\:2080 = 1.8",
   ImageSize -> {340, 290}, Sequence @@ l4Style];
(* (b) bifurcation diagram: reef health against transparency *)
branchN[v_] := Table[With[{q = Append[p4, "beta0" -> b]}, {b, nOf[q, v], Max[reefEig[q, v]] < 0}], {b, 0.3, 2.3, 0.005}];
l4b = Show[
   Graphics[Table[{reefCol[v], AbsoluteThickness[3], Line /@ (Select[Split[branchN[v], #1[[3]] == #2[[3]] &], #[[1, 3]] &][[All, All, 1 ;; 2]]),
       AbsoluteThickness[1.3], Dashing[{0.012, 0.01}], Line /@ (Select[Split[branchN[v], #1[[3]] == #2[[3]] &], ! #[[1, 3]] &][[All, All, 1 ;; 2]])}, {v, {"H", "C", "S"}}]],
   ListPlot[{{#[[1]], #[[2, 4]]} & /@ sw4up[[1 ;; -1 ;; 4]], {#[[1]], #[[2, 4]]} & /@ sw4down[[1 ;; -1 ;; 4]]}, PlotMarkers -> {{"\[EmptyUpTriangle]", 10}, {"\[EmptyDownTriangle]", 10}}, PlotStyle -> {Black, Black}],
   Graphics[{Black, AbsoluteThickness[1.3], Arrowheads[0.035], Arrow[{{thr4[[4]], 0.645}, {thr4[[4]], nOf[Append[p4, "beta0" -> thr4[[4]]], "S"] - 0.012}}],
     Arrow[{{thr4[[3]], nOf[Append[p4, "beta0" -> thr4[[3]]], "S"] + 0.01}, {thr4[[3]], 0.988}}], Arrow[{{thr4[[1]], 0.988}, {thr4[[1]], nOf[Append[p4, "beta0" -> thr4[[1]]], "S"] + 0.012}}],
     Arrow[{{thr4[[2]], nOf[Append[p4, "beta0" -> thr4[[2]]], "S"] - 0.01}, {thr4[[2]], 0.642}}],
     Text[Style["honest", 12, FontFamily -> "Arial", cwCol["honest"]], {2.28, 1.012}, {1, -1}], Text[Style["tactful", 12, FontFamily -> "Arial", cwCol["tactful"]], {1.25, 0.8}, {-1, 1}],
     Text[Style["corrupt", 12, FontFamily -> "Arial", cwCol["cheat"]], {0.32, 0.615}, {-1, 1}]}],
   PlotRange -> {{0.3, 2.3}, {0.58, 1.04}}, FrameLabel -> {"transparency \[Beta]\:2080 (audience on a full reef)", "client abundance N"}, PlotLabel -> "(b) Hysteresis in transparency",
   ImageSize -> {340, 290}, Sequence @@ l4Style];
registerFig["fig06_level4", Grid[{{l4a, l4b}}, Spacings -> {2, 0}]];
(* seasons figure *)
qTS = Join[p4, <|"beta0" -> 1.7, "eps" -> 0.6|>];
tsSol = run4[qTS, startsFor["H"], 130 qTS["year"], PrecisionGoal -> 8, AccuracyGoal -> 10, MaxSteps -> Infinity];
l5a = Plot[{tsSol[[3]][t qTS["year"]], tsSol[[4]][t qTS["year"]]}, {t, 0, 130}, PlotRange -> {-0.02, 1.04}, PlotPoints -> 4000, MaxRecursion -> 0,
   PlotStyle -> {Directive[cwCol["tactful"], AbsoluteThickness[1]], Directive[cwCol["clients"], AbsoluteThickness[2.2]]},
   FrameLabel -> {"years", "share or abundance"}, PlotLabel -> "(a) Seasons near the honest reef's threshold: \[Beta]\:2080 = 1.70, \[CurlyEpsilon] = 0.6",
   Epilog -> {Text[Style["tactful share s (rises each summer)", 12, FontFamily -> "Arial", cwCol["tactful"]], {3, 0.3}, {-1, 0}],
     Text[Style["client abundance N", 12, FontFamily -> "Arial", cwCol["clients"]], {3, 0.9}, {-1, 0}],
     Text[Style["tips to the tactful reef", 12, FontFamily -> "Arial", GrayLevel[0.3]], {100, 0.6}, {-1, 0}]}, ImageSize -> {690, 210}, Evaluate[Sequence @@ l4Style]];
caseCol = {cwCol["cheat"], Lighter[cwCol["tactful"], 0.3], cwCol["tactful"], Darker[cwCol["tactful"], 0.3], cwCol["honest"]};
l5b = ListPlot[Table[Flatten[Table[{epsGrid[[j]], z[[4]]}, {j, Length[epsGrid]}, {z, chaosScan4[[i, j, "strobe"]]}], 1], {i, Length[cases4]}],
   PlotStyle -> caseCol, PlotMarkers -> {"\[FilledCircle]", 7}, PlotRange -> {{-0.03, 0.98}, {0.6, 1.05}},
   FrameLabel -> {"seasonal amplitude \[CurlyEpsilon]", "N, once a year (30 years)"}, PlotLabel -> "(b) Once-a-year snapshot",
   Epilog -> MapThread[Text[Style[#3, 10, FontFamily -> "Arial", #1], {0.0, #2 + 0.018}, {-1, 0}] &, {caseCol, {0.63, 0.678, 0.754, 0.937, 1.0}, {"\[Beta]\:2080 = 0.68, corrupt", "\[Beta]\:2080 = 0.68, tactful", "\[Beta]\:2080 = 1, tactful", "\[Beta]\:2080 = 1.77, tactful", "\[Beta]\:2080 = 1.77, honest"}}],
   ImageSize -> {340, 250}, Evaluate[Sequence @@ l4Style]];
divCases = {{1.77, 0.6, "H"}, {1., 0.95, "S"}, {0.68, 0.95, "C"}};
divCurves = Table[With[{q = Join[p4, <|"beta0" -> dc[[1]], "eps" -> dc[[2]]|>]}, Module[{x = startsFor[dc[[3]]], solA, solB, Y = q["year"]},
     Do[x = Through[run4[q, x, Y, PrecisionGoal -> 10, AccuracyGoal -> 12][Y]], {60}];
     solA = run4[q, x, 15 Y, PrecisionGoal -> 13, AccuracyGoal -> 16]; solB = run4[q, x + 10.^-6 Normalize[{1., -0.5, -0.5, 1.}], 15 Y, PrecisionGoal -> 13, AccuracyGoal -> 16];
     Table[{t/Y, Log10[Norm[Through[solA[t]] - Through[solB[t]]]]}, {t, 0., 15 Y, Y/8}]]], {dc, divCases}];
l5c = ListLinePlot[divCurves, PlotStyle -> {Directive[cwCol["honest"], AbsoluteThickness[2]], Directive[cwCol["tactful"], AbsoluteThickness[2]], Directive[cwCol["cheat"], AbsoluteThickness[2]]},
   FrameLabel -> {"years", "log\:2081\:2080 separation"}, PlotLabel -> "(c) Two nearby reefs converge",
   PlotLegends -> Placed[LineLegend[{"\[Beta]\:2080 = 1.77, \[CurlyEpsilon] = 0.6, honest", "\[Beta]\:2080 = 1, \[CurlyEpsilon] = 0.95", "\[Beta]\:2080 = 0.68, \[CurlyEpsilon] = 0.95"}, LabelStyle -> Directive[FontFamily -> "Arial", 10, GrayLevel[0.1]], LegendMarkerSize -> {14, 8}], {0.7, 0.8}],
   ImageSize -> {340, 250}, Evaluate[Sequence @@ l4Style]];
registerFig["fig07_seasons", Grid[{{l5a, SpanFromLeft}, {l5b, l5c}}, Spacings -> {2, 1}]]

(*@Section*)
(* 7. Interventions and ensembles *)

(*@Text*)
(* Headline intervention B, transparency: the audience on a full reef, beta0 (human parallel: reviews and hygiene ratings). Secondary intervention A, competition: cleaner density, entering through gamma0 = clients per cleaner on a full reef (removing half the cleaners doubles gamma0). Every claim is a model prediction from the Level 4 model. *)

(*@Subsection*)
(* 7.1 A transparency campaign: raise beta0, then relax it *)

(*@Input*)
campaignRun[q_, segs_, x0_] := Module[{x = x0, t0 = 0., out = {}, sol, qq, T},
   Do[qq = Append[q, "beta0" -> seg[[1]]]; T = seg[[2]] q["year"];
    sol = run4[qq, x, T, PrecisionGoal -> 8, AccuracyGoal -> 10];
    AppendTo[out, Table[With[{y = Through[sol[t]]}, {(t0 + t)/q["year"], y[[4]], cheatRate3[qN[qq, y[[4]]], Most[y]]}], {t, 0., T, q["year"]/20}]];
    x = Through[sol[T]]; t0 += T, {seg, segs}]; Flatten[out, 1]];
reefAtBaseline = Through[run4[p4, startsFor["S"], 60 p4["year"], PrecisionGoal -> 8, AccuracyGoal -> 10][60 p4["year"]]];
campKeep = campaignRun[p4, {{1., 10}, {2., 30}, {1.75, 60}}, reefAtBaseline];
campRelax = campaignRun[p4, {{1., 10}, {2., 30}, {1.6, 60}}, reefAtBaseline];
campaign4 = <|"baseline reef: N, share bitten" -> {reefAtBaseline[[4]], cheatRate3[qN[p4, reefAtBaseline[[4]]], Most[reefAtBaseline]]},
   "years after raising beta0 to 2 until fewer than 5% of clients are bitten" -> SelectFirst[campKeep, #[[1]] > 10 && #[[3]] < 0.05 &][[1]] - 10,
   "end of campaign (year 40): N, bitten" -> Rest[SelectFirst[campKeep, #[[1]] >= 40 &]],
   "relaxed to 1.75, year 100: N, bitten" -> Rest[Last[campKeep]], "relaxed to 1.6, year 100: N, bitten" -> Rest[Last[campRelax]]|>

(*@Subsection*)
(* 7.2 Competition: the removal experiment and the transparency x competition map *)

(*@Input*)
reefSet[q_] := Select[{"H", "C", "S"}, Max[reefEig[q, #]] < 0 &];
biteS[q_] := cheatRate3[qN[q, nS[q]], {0, 0, 1}];
removal4 = Table[With[{q = Append[p4, "gamma0" -> g0]}, <|"gamma0" -> g0, "stable reefs at beta0 = 1" -> reefSet[q], "N" -> nS[q], "share bitten" -> biteS[q]|>], {g0, {1., 2.}}];
gGrid = 2.^Range[-2, 2, 1/15]; bGridMap = Range[0.3, 2.5, 0.02];
mapIG = Table[StringRiffle[Sort[reefSet[Join[p4, <|"beta0" -> b, "gamma0" -> g|>]]], "+"], {g, gGrid}, {b, bGridMap}];
{removal4, Tally[Flatten[mapIG]]}

(*@Subsection*)
(* 7.3 Parameter ensemble: how certain are the tipping points? *)

(*@Text*)
(* 1000 draws: every assumed parameter multiplied by an independent uniform factor in [0.7, 1.3] (client shares renormalised), and the Hill steepness n drawn from [2, 4]. For each draw the three thresholds are solved as roots in A, the chance of being watched (a one-dimensional root along the tactful reef's N(A)), which reproduces the Level 4 values exactly at baseline. Sensitivity is the Spearman rank correlation between each parameter's factor and each threshold. A random subset of 30 draws is checked by 100-year simulations just above and below the two honest-reef thresholds; where a threshold is reached only weakly, the trial rate mu shifts it slightly, so failures at +-0.05 are re-checked at +-0.1. *)

(*@Input*)
invAn[a_, n_] := If[0 < a < 1, (a/(1 - a))^(1/n), If[a <= 0, 0., Infinity]];
rootInA[f_] := Module[{as = Range[0.0005, 0.9995, 0.002], vals, i}, vals = f /@ as; i = SelectFirst[Range[Length[as] - 1], Sign[vals[[#]]] != Sign[vals[[# + 1]]] &];
   If[MissingQ[i], Missing[], a /. FindRoot[f[a], {a, as[[i]], as[[i + 1]]}, Method -> "Brent"]]];
thrSet[q_] := Module[{T = Function[g, q["T0"]/(1 + g)], L = Function[g, q["l0"] q["rho"]/(q["rho"] + g)], r = q["r"], v = q["v"], p = q["p"], P = q["P"], D = q["D"],
    k = q["kappa"], d = q["delta"], n = q["n"], g0 = q["gamma0"], Na, aH, aSH, aCS, X},
   Na = Function[a, 1 - d (1 - a) (1 - p)];
   aH = Max[0, Quiet@rootInA[Function[a, (1 - a) ((r + v) T[g0] - r P - v L[g0]) - k]] /. Missing[] -> If[(r + v) T[g0] - r P - v L[g0] - k > 0, 1., 0.], T[g0] - r P - p D - v L[g0]];
   aSH = rootInA[Function[a, (1 - a) ((r + v) T[g0 Na[a]] - r P - v L[g0 Na[a]] a) - k]];
   X = (r + v) T[g0 (1 - d)] - r P;
   aCS = If[1 - X > 0, (k - p (D - T[g0 (1 - d)]))/(1 - X), Missing[]];
   <|"honest lost below" -> invAn[aH, n], "honest regained above" -> If[MissingQ[aSH], Missing[], invAn[aSH, n]/Na[aSH]], "corrupt rescued above" -> If[MissingQ[aCS], Missing[], invAn[aCS, n]/(1 - d)]|>];
thrBaseline = thrSet[p4];
SeedRandom[11];
ensKeys = {"T0", "l0", "rho", "P", "D", "kappa", "delta"};
drawQ[] := Module[{m = AssociationThread[ensKeys, RandomReal[{0.7, 1.3}, Length[ensKeys]]], mix = {0.45, 0.5, 0.05} RandomReal[{0.7, 1.3}, 3], nn = RandomReal[{2, 4}]},
   mix = mix/Total[mix];
   {Join[p4, AssociationMap[p4[#] m[#] &, ensKeys], <|"r" -> mix[[1]], "v" -> mix[[2]], "p" -> mix[[3]], "n" -> nn|>], Join[m, <|"n" -> nn, "r" -> mix[[1]], "p" -> mix[[3]]|>]}];
ensemble = Table[With[{dq = drawQ[]}, <|"q" -> dq[[1]], "draw" -> dq[[2]], "thr" -> thrSet[dq[[1]]]|>], {1000}];
thrNames = {"honest lost below", "honest regained above", "corrupt rescued above"};
thrTab = Table[ensemble[[All, "thr", key]], {key, thrNames}];
summ[x_] := With[{y = Select[x, NumericQ[#] && # < 10 &]}, <|"valid" -> Length[y], "median" -> Median[y], "5-95%" -> Quantile[y, {0.05, 0.95}]|>];
widthH = Select[MapThread[If[NumericQ[#1] && NumericQ[#2] && #2 < 10, #2 - #1, Missing[]] &, Most[thrTab]], NumericQ];
sensPars = {"T0", "n", "kappa", "l0", "P", "D", "delta", "p"};
sens = Table[With[{pairs = Select[Transpose[{ensemble[[All, "draw", par]], thrTab[[k]]}], NumericQ[#[[2]]] && #[[2]] < 10 &]}, SpearmanRho[pairs[[All, 1]], pairs[[All, 2]]]], {par, sensPars}, {k, 3}];
compDir = Table[{thrSet[Append[e["q"], "gamma0" -> 2.]][[1]] - e["thr", "honest lost below"]}, {e, ensemble}];
SeedRandom[5]; chk = RandomSample[ensemble, 30];
endReef[q_, x0_] := domin[Through[run4[q, x0, 100 q["year"], PrecisionGoal -> 8, AccuracyGoal -> 10][100 q["year"]]]];
honestChk[q_, b_, m_] := {endReef[Append[q, "beta0" -> b + m], startsFor["H"]] === "H", endReef[Append[q, "beta0" -> b - m], startsFor["H"]] =!= "H"};
simChk = Table[With[{q = e["q"], tl = e["thr", "honest lost below"], tr = e["thr", "honest regained above"]},
    Join[If[And @@ honestChk[q, tl, 0.05], {True, True}, honestChk[q, tl, 0.1]],
     {If[NumericQ[tr] && tr < 5, endReef[Append[q, "beta0" -> tr + 0.05], startsFor["S"]] === "H", True],
      If[NumericQ[tr] && tr < 5 && tr - 0.05 > tl, endReef[Append[q, "beta0" -> tr - 0.05], startsFor["S"]] === "S", True]}]], {e, chk}];
ensembleSummary = <|"baseline thresholds" -> thrBaseline, "thresholds over 1000 draws" -> AssociationThread[thrNames, summ /@ thrTab],
   "honest hysteresis width: median, 5-95%, share of draws > 0" -> {Median[widthH], Quantile[widthH, {0.05, 0.95}], N@Count[widthH, _?Positive]/Length[widthH]},
   "Spearman rank correlations {lost, regained, rescued}" -> AssociationThread[sensPars, Map[Round[#, 0.01] &, sens, {2}]],
   "share of draws in which halving cleaners lowers the honest threshold" -> N@Count[compDir[[All, 1]], _?Negative]/1000,
   "simulation spot-check: tests passed of 120" -> Count[Flatten[simChk], True]|>

(*@Subsection*)
(* 7.4 Initial-condition ensemble: where does history decide? *)

(*@Text*)
(* At each transparency, 100 reefs start from random strategy shares (uniform on the triangle) and random client abundance in [0.6, 1] and run for 80 years. *)

(*@Input*)
SeedRandom[21];
randStart[] := Append[RandomVariate[DirichletDistribution[{1, 1, 1}]] /. {a_, b_} :> {a, b, 1 - a - b}, RandomReal[{0.6, 1.}]];
bBasin = Range[0.4, 2.2, 0.05];
basin4 = Table[With[{q = Append[p4, "beta0" -> b]}, {b, Counts[Table[domin[Through[run4[q, randStart[], 80 q["year"], PrecisionGoal -> 8, AccuracyGoal -> 10][80 q["year"]]]], {100}]]}], {b, bBasin}];
Select[basin4, Length[#[[2]]] > 1 &]

(*@Subsection*)
(* 7.5 Figure: interventions and ensembles *)

(*@Input*)
l6a = ListLinePlot[{campKeep[[All, {1, 3}]], campRelax[[All, {1, 3}]], campKeep[[All, {1, 2}]]}, PlotRange -> {{0, 100}, {-0.02, 1.02}},
   PlotStyle -> {Directive[cwCol["honest"], AbsoluteThickness[2.2]], Directive[cwCol["cheat"], Dashed, AbsoluteThickness[1.8]], Directive[cwCol["clients"], AbsoluteThickness[2]]},
   FrameLabel -> {"years", "share bitten, or N"}, PlotLabel -> "(a) A transparency campaign",
   Epilog -> {GrayLevel[0.3],
     Text[Style["\[Beta]\:2080 = 1", 11, FontFamily -> "Arial"], {5, 0.95}], Text[Style["\[Beta]\:2080 = 2", 11, FontFamily -> "Arial"], {25, 0.95}],
     Text[Style["relaxed to 1.75: stays honest", 11, FontFamily -> "Arial", cwCol["honest"]], {98, 0.07}, {1, 0}],
     Text[Style["relaxed to 1.6: relapses", 11, FontFamily -> "Arial", cwCol["cheat"]], {98, 0.3}, {1, 0}],
     Text[Style["clients N", 11, FontFamily -> "Arial", cwCol["clients"]], {42, 0.88}, {-1, 0}]},
   Prolog -> {GrayLevel[0.93], Rectangle[{10, -0.02}, {40, 1.02}]}, ImageSize -> {340, 260}, Evaluate[Sequence @@ l4Style]];
mapCol = Join[regCol3, <|"C+H" -> Lighter[Blend[{cwCol["cheat"], cwCol["honest"]}], 0.45], "C+H+S" -> GrayLevel[0.75], "" -> GrayLevel[0.9]|>];
l6b = Show[Graphics[Raster[Map[List @@ ColorConvert[Lookup[mapCol, #, GrayLevel[0.5]], "RGB"] &, mapIG, {2}], {{0.3, -2.}, {2.5, 2.}}],
     Frame -> True, FrameLabel -> {"transparency \[Beta]\:2080", "clients per cleaner \[Gamma]\:2080"}, PlotLabel -> "(b) Transparency \[Times] competition",
     FrameTicks -> {{{#, ToString[2.^#]} & /@ Range[-2, 2], None}, {Automatic, None}}, PlotRange -> {{0.3, 2.5}, {-2, 2}},
     ImageSize -> {340, 260}, Sequence @@ l4Style],
    Graphics[{Black, AbsolutePointSize[8], Point[{1., 0.}], AbsoluteThickness[1.4], Arrowheads[0.04], Arrow[{{1., 0.}, {1., 1.}}], Arrow[{{1., 0.}, {1.95, 0.}}],
      Text[Style["baseline", 11, FontFamily -> "Arial"], {0.95, -0.15}, {1, 0}], Text[Style["remove half\nthe cleaners", 11, FontFamily -> "Arial"], {1.05, 0.8}, {-1, 0}],
      Text[Style["cheat", 12, FontFamily -> "Arial"], {0.45, -1.5}], Text[Style["tactful", 12, FontFamily -> "Arial"], {1.1, -1.2}], Text[Style["honest", 12, FontFamily -> "Arial"], {2.2, 1.3}]}]];
l6c = BarChart[sens, ChartLayout -> "Grouped", BarOrigin -> Left, ChartStyle -> {cwCol["honest"], Darker[cwCol["honest"], 0.3], cwCol["cheat"]},
   ChartLabels -> {{"temptation T\:2080", "steepness n", "monitoring \[Kappa]", "client value \[Lambda]\:2080", "chase P", "danger D", "\[Delta] (client loss)", "predator share"}, None},
   ChartLegends -> Placed[SwatchLegend[{cwCol["honest"], Darker[cwCol["honest"], 0.3], cwCol["cheat"]}, {"honest lost", "honest regained", "corrupt rescued"}, LabelStyle -> Directive[FontFamily -> "Arial", 10, GrayLevel[0.1]]], {0.8, 0.6}],
   Frame -> True, FrameLabel -> {None, "rank correlation with the threshold"}, PlotLabel -> "(c) What the tipping points depend on", PlotRange -> {-0.8, 0.8},
   ImageSize -> {340, 260}, FrameStyle -> Directive[GrayLevel[0.25], 12], LabelStyle -> Directive[GrayLevel[0.1], FontFamily -> "Arial", 11], AspectRatio -> Full, ImagePadding -> {{110, 12}, {45, 25}}];
basinFrac = Table[{#[[1]], Lookup[#[[2]], v, 0]/100.} & /@ basin4, {v, {"C", "S", "H"}}];
l6d = ListLinePlot[Accumulate[basinFrac[[All, All, 2]]], DataRange -> {0.4, 2.2}, Filling -> {1 -> Axis, 2 -> {1}, 3 -> {2}},
   FillingStyle -> {1 -> regCol3["C"], 2 -> regCol3["S"], 3 -> regCol3["H"]}, PlotStyle -> GrayLevel[0.4], PlotRange -> {{0.4, 2.2}, {0, 1}},
   FrameLabel -> {"transparency \[Beta]\:2080", "share of random starts"}, PlotLabel -> "(d) Where history decides",
   Epilog -> {Text[Style["end corrupt", 11, FontFamily -> "Arial"], {0.5, 0.5}, {-1, 0}], Text[Style["end tactful", 11, FontFamily -> "Arial"], {1.1, 0.5}],
     Text[Style["end honest", 11, FontFamily -> "Arial"], {2.1, 0.5}, {1, 0}]}, ImageSize -> {340, 260}, Evaluate[Sequence @@ l4Style]];
registerFig["fig08_interventions", Grid[{{l6a, l6b}, {l6c, l6d}}, Spacings -> {2, 1}]]

(*@Subsection*)
(* 7.6 Interactive version *)

(*@Text*)
(* Move the sliders to set transparency, clients per cleaner and the seasonal amplitude, choose the starting reef, and see the next 60 years: share of clients bitten (red) and client abundance (gold). *)

(*@Input*)
Manipulate[
 With[{q = Join[p4, <|"beta0" -> b0, "gamma0" -> g0, "eps" -> e|>]},
  With[{sol = run4[q, startsFor[start], 60 q["year"], PrecisionGoal -> 6, AccuracyGoal -> 8]},
   Plot[{cheatRate3[qN[q, sol[[4]][t q["year"]]], Through[Most[sol][t q["year"]]]], sol[[4]][t q["year"]]}, {t, 0, 60}, PlotRange -> {0, 1.02}, PlotPoints -> 400,
    PlotStyle -> {cwCol["cheat"], cwCol["clients"]}, PlotLegends -> {"share bitten", "client abundance N"}, FrameLabel -> {"years", ""}, Evaluate[Sequence @@ cwStyle]]]],
 {{b0, 1., "transparency beta0"}, 0.3, 2.5}, {{g0, 1., "clients per cleaner gamma0"}, 0.25, 4}, {{e, 0., "seasonal amplitude eps"}, 0, 0.95},
 {{start, "S", "starting reef"}, {"H" -> "honest", "S" -> "tactful", "C" -> "corrupt"}}, ContinuousAction -> False]

(*@Section*)
(* Export all figures *)

(*@Text*)
(* Writes every registered figure to figures/<name>.png at 300 dpi. These files are the figures used in the report. The front end is switched to light mode for this session first, so the figures have a white background even if Mathematica is set to dark mode. *)

(*@Input*)
Quiet@CreateDirectory[$figDir];
UsingFrontEnd[SetOptions[$FrontEndSession, LightDark -> "Light"];
  KeyValueMap[Export[FileNameJoin[{$figDir, #1 <> ".png"}], #2, ImageResolution -> 300] &, figures]]
