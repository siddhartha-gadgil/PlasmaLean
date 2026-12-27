/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnProfile

/-! # One-dimensional Maxwell formula throughout the occupied ball -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

variable {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i} {T ρ M N P R W h b : ℝ}
    {F : ℝ → Total → Total} {p : 0 ≤ T} {k : MaxwellGroup.Kernel}
    {x₀ : Total} {u : History T} {f : ℝ → Total}
    {H : ℝ → Space} {v : MemLp (traceField axis W H) 2 volume}
    (r : Model m q pm k p noField axis W ρ M N P R F x₀ (RelBackground.coilState v) u f)
    (unit : k.UnitAt h) (small : h ≤ 1) (tangent : ∀ z, H z 2 = 0)
    (wide : (R+T+T+1)+T+2+2*(R+T+T+1) ≤ W)

include unit small tangent wide

theorem Model.planar {t : ℝ} (ht : t ∈ Icc 0 T)
    {x : Space} (hx : x ∈ closedBall (0:Space) (R+T)) :
    (E k p u).val t x = Planar.Line.electric (profile k (RelBackground.coilState v))
        r.signal (t,⟪x,axis⟫) ∧
    (B k p noField u).val t x = Planar.Line.magnetic (profile k (RelBackground.coilState v))
        r.signal (t,⟪x,axis⟫) := by
  have d := fun s (hs : s ∈ Icc 0 T) x (hx : x ∈ closedBall (0:Space) (R+T+T+1)) =>
    r.axis_eq unit small wide (fun _ a _ => trace_invariant v a (by linarith)) hs hx
  have l : |⟪x,axis⟫| ≤ R+T := by
    have j := abs_real_inner_le_norm x axis
    rw [axis_norm,mul_one] at j
    exact j.trans (mem_closedBall_zero_iff.mp hx)
  have h₀ := dalembert k (RelBackground.coilState v) r.drive_cont
    (profile k (RelBackground.coilState v)) r.signal r.signal_cont (r := R+T) d
    (fun x _ => RelBackground.no_electric v k _) (fun _ _ => rfl)
    (fun _ _ => profile_tangent v tangent _) (fun s _ x _ => by rw [Model.signal,neg_neg])
    (fun s _ x _ => r.no_magnetic s _) l ht
  change readE (k.observe (u (projIcc 0 T p t)) x) = _ ∧
    readB (k.observe (u (projIcc 0 T p t)) x) + (0:Space) = _
  rw [projIcc_of_mem p ht,r.driven,add_zero]
  have j := d t ht x (closedBall_subset_closedBall (by linarith : R+T ≤ R+T+T+1) hx)
  simp only [j]
  exact h₀

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
