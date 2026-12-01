Require Export Coq.ZArith.ZArith Coq.Lists.List Coq.Strings.String Coq.micromega.Lia.
From AUXLib Require Export int_auto ListLib.
From SimpleC.SL Require Export Mem SeparationLogic.
Require Export Logic.LogicGenerator.demo932.Interface.
From PVbench.Projects.H_two_way_problem.rocq Require Export string_model.
From PVbench.Projects.H_two_way_problem.rocq.groundtruth Require Export solution_goal.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.
Local Opaque UCharArray.full UCharArray.missing_i UIntArray.full UIntArray.missing_i.
Ltac two_way_entailer :=
 lazymatch goal with
 | |- _ |-- ?Q && ?R => apply _derivable1_andp_intros;[two_way_entailer|two_way_entailer]
 | |- _ |-- “ ?B ” => apply(derivable1s_coq_prop_r B);try solve[assumption|reflexivity|lia]
 | |- _ => entailer_with ltac:(lia)
 end.
