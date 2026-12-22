module
public import Solution.Budget91

/- The least nonnegative solution is obtained by increasing finite
   truncations. All routings have the same value at the empty pair. -/
@[expose] public section
namespace Grid91.Dual
open BinaryInput Filter Set Topology
noncomputable section
set_option autoImplicit false

def least (A w : Field2) : Field2 :=
  fun a b => sSup (range fun k => iterate A w k a b)

theorem point_limit {A w : Field2} (hA : ∀ a b, 0 ≤ A a b) (hw : Routing w)
    (bd : ∀ a b, BddAbove (range fun k => iterate A w k a b)) (a b) :
    Tendsto (fun k => iterate A w k a b) atTop (𝓝 (least A w a b)) := by
  have m : Monotone (fun k => iterate A w k a b) :=
    monotone_nat_of_le_succ fun k => iterate_inc hA hw k a b
  refine tendsto_order.mpr ⟨fun x hx => ?_,fun y hy => ?_⟩
  · obtain ⟨_,⟨i,rfl⟩,hi⟩ := exists_lt_of_lt_csSup (range_nonempty _) hx
    exact (eventually_ge_atTop i).mono fun j hj => hi.trans_le (m hj)
  · exact Eventually.of_forall fun k => lt_of_le_of_lt (le_csSup (bd a b) (mem_range_self k)) hy

theorem least_nn {A w : Field2} (bd : ∀ a b, BddAbove (range fun k => iterate A w k a b))
    (a b) : 0 ≤ least A w a b :=
  le_csSup (bd a b) (mem_range_self 0)

theorem minimal {A w G : Field2} (hw : Routing w) (gn : ∀ a b, 0 ≤ G a b)
    (sg : ∀ a b, step A w G a b ≤ G a b) (a b) : least A w a b ≤ G a b := by
  apply csSup_le (range_nonempty _)
  rintro _ ⟨k,rfl⟩
  induction k generalizing a b with
  | zero => exact gn a b
  | succ k ih => exact (mono A hw ih a b).trans (sg a b)

theorem equation {A w : Field2} (hA : ∀ a b, 0 ≤ A a b) (hw : Routing w)
    (bd : ∀ a b, BddAbove (range fun k => iterate A w k a b)) (a b) :
    least A w a b = step A w (least A w) a b := by
  have lim := point_limit hA hw bd
  have next : Tendsto (fun k : Nat => k+1) atTop atTop :=
    tendsto_atTop_mono (f := fun k => k) (fun k => Nat.le_succ k) tendsto_id
  have l : Tendsto (fun k => iterate A w (k+1) a b) atTop (𝓝 (least A w a b)) :=
    (lim a b).comp next
  have u (c : Bool) : Tendsto (fun k => first w (iterate A w k) (c::a) b)
      atTop (𝓝 (first w (least A w) (c::a) b)) :=
    tendsto_const_nhds.mul (lim _ _)
  have v (c : Bool) : Tendsto (fun k => second w (iterate A w k) a (c::b))
      atTop (𝓝 (second w (least A w) a (c::b))) :=
    tendsto_const_nhds.mul (lim _ _)
  have z : Tendsto (fun k => step A w (iterate A w k) a b)
      atTop (𝓝 (step A w (least A w) a b)) := by
    unfold step
    exact (tendsto_const_nhds.add (((u false).add (u true)).div_const 2)).add
      (((v false).add (v true)).div_const 2)
  exact tendsto_nhds_unique l z

theorem root {w u : Field2} (hw : Routing w) (hu : Routing u) (A : Field2) :
    least A w [] [] = least A u [] [] := by
  have e : (fun k => iterate A w k [] []) = (fun k => iterate A u k [] []) := by
    funext k
    exact total_eq hw hu A k 0
  unfold least
  rw [e]

theorem root_le {A w : Field2} (hw : Routing w) {r : ℝ} (rp : 0 < r) (hr : r < 1)
    (h : ∀ i j, E A i j ≤ r^(i+j)) : least A w [] [] ≤ 1/(1-r)^2 := by
  apply csSup_le (range_nonempty _)
  rintro _ ⟨k,rfl⟩
  have bound := controlled hw rp hr h k 0
  change iterate A w k [] [] ≤ budget r 0 at bound
  simpa only [budget,Nat.cast_zero,zero_mul,add_zero,pow_zero,one_mul] using bound

#print axioms equation
#print axioms root
end
end Grid91.Dual
