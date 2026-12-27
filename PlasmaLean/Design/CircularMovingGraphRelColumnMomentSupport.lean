/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMomentIdentity
public import PlasmaLean.Design.CircularMovingGraphRelColumnMomentum

/-! # Compact support at finite times from bounded launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
namespace Column

open Mild.Pulse
variable {q m : Fin 6 → ℝ} {T ρ M N P δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {D H : Flight.Field} {x₀ : Total} {f : ℝ → Total}
    (r : Solves (transport m q pm D H 1) (ρ+δ⁻¹) (a.gain h δ) x₀ T f)

include r in
theorem supported {R : ℝ} (pd : 0 < δ) (pr : 0 ≤ R)
    (start : ∀ᵐ z ∂ν, z.1 ∉ closedBall 0 R → x₀ z = 0)
    (off : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 P → x₀ z = 0) :
    Supported T f ∧ Supported T (fun s => a.net h δ s (f s)) := by
  let g := fun _ : ℝ => ‖q‖ * D.bound
  have cg : Continuous g := continuous_const
  have b (s : ℝ) (_ : s ∈ Icc 0 T) (x : Space) (_ : x ∈ closedBall (0:Space) (R+T)) :
      ‖q‖ * ‖D.val s x‖ ≤ g s := mul_le_mul_of_nonneg_left (D.size s x) (norm_nonneg _)
  have loc (t) (ht : t ∈ Icc 0 T) :=
    momentum pm D H a h pd pr cg b start off r ht
  have phys (t) (ht : t ∈ Icc 0 T) :=
    (mild_support m q pm D H 0 R (a.bounded h pd).loss (Pulse.gain a h δ)
      (fun v hv => a.local_gain h δ v hv _ _) start r ht).1
  obtain ⟨L,b⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((radius_cont P cg).continuousOn (s := Icc 0 T))
  let C := Icc 0 T ×ˢ (closedBall (0 : Space) (R+T) ×ˢ closedBall (0 : Space) (max P L))
  have cp : IsCompact C := isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  suffices e : ∀ t ∈ Icc 0 T, ∀ᵐ z ∂ν, (t,z.1,z.2.2) ∉ C → f t z = 0 ∧ a.net h δ t (f t) z = 0 by
    exact ⟨⟨C,cp,fun t ht => (e t ht).mono fun _ j x => (j x).1⟩,⟨C,cp,fun t ht => (e t ht).mono fun _ j x => (j x).2⟩⟩
  intro t ht
  have x := phys t ht
  have y : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 (max P L) → f t z = 0 := by
    have le := (le_abs_self _).trans ((b t ht).trans (le_max_right P L))
    exact (loc t ht).mono fun z e h => e (mt (@closedBall_subset_closedBall Space _
      0 _ _ le _) h)
  filter_upwards [x,y,a.local_gain h δ t ht 0 (R+t) (f t) x,
    a.momentum h δ t ht _ (le_max_left P L) (f t) y,
    Lp.coeFn_sub (a.gain h δ t (f t)) ((ρ+δ⁻¹) • f t),Lp.coeFn_smul (ρ+δ⁻¹) (f t)]
    with z i j v w l s off
  have pair : f t z = 0 ∧ a.gain h δ t (f t) z = 0 := by
    by_cases hx : z.1 ∈ closedBall 0 (R+t)
    · have hy : z.2.2 ∉ closedBall 0 (max P L) :=
        fun hy => off ⟨ht,closedBall_subset_closedBall (add_le_add_right ht.2 R) hx,hy⟩
      exact ⟨j hy,w hy⟩
    exact ⟨i hx,v hx⟩
  exact ⟨pair.1,by rw [Source.net,l,Pi.sub_apply,s,Pi.smul_apply,pair.1,pair.2,smul_zero,sub_zero]⟩

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
