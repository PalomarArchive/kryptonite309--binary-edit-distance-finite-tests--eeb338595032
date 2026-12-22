module
public import Solution.BookDual91
public import Solution.Example91
public import Solution.Script91
public import Solution.K4Full

@[expose] public section
namespace Edit91
open Grid91 Grid91.K4
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem witness : Grid91.Dual.Feasible
    (((108946200391151:Nat):ℝ)/((100000000000000:Nat):ℝ))
    (((53794443759467:Nat):ℝ)/((100000000000000:Nat):ℝ)) :=
  Grid91.Dual.from_table (b := k.book) (k.complete mirrored initial coverage)
    ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem strict : (691 : ℝ) / 2500 < C91 :=
  Grid91.Dual.sufficient (by positivity) (by positivity) (by norm_num)
    witness (by decide) (Grid91.from_nat (by decide) (by decide +kernel))

#print axioms BinaryInput.script_minimum
#print axioms BinaryInput.uniform
#print axioms converges
#print axioms Grid91.Dual.routing_iff
#print axioms Grid91.Dual.signed_iff
#print axioms Grid91.Dual.plan_iff
#print axioms Grid91.Dual.optimum
#print axioms Grid91.Dual.error_bound
#print axioms Grid91.Dual.length_exists
#print axioms Grid91.Dual.finite_iff
#print axioms Grid91.Dual.moment_iff
#print axioms Grid91.Dual.confidence
#print axioms Grid91.Dual.design
#print axioms witness
#print axioms strict
end Edit91
