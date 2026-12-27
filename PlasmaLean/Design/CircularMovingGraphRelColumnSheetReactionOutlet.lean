/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnSheetReaction

/-! # Orthogonal covariance of physical cell reactions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Sheet
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Rel.Kernel Kernel.Local Kernel.Local.Reaction Rel.Transfer Flight Flight.Species
open scoped ENNReal
open scoped RealInnerProductSpace ContDiff

variable (R : Space ≃ₗᵢ[ℝ] Space) {P : Parameters} {u : Cell} {C L : ℝ}
    {out : Outcome}

theorem test_outlet (h : Kinetic.Packed P C L u) (o : Outlet out)
    {f : Space → ℝ} (mf : Measurable f) {B : ℝ} (b : ∀ x, ‖f x‖ ≤ B) :
    (∫ x, Reaction.density P out u x * f x) = rawScore P (Local.observe out f) u := by
  rw [← score_raw P _ h.fuel]
  exact o.test P u mf b

theorem outlet_int (P : Parameters) (u : Cell) (o : Outlet out) :
    Integrable (Reaction.density P out u) := by
  simpa only [mul_one] using o.moment P u (continuous_const (y:=(1:ℝ)))

theorem outlet (h : Kinetic.Packed P C L u) (o : Outlet out)
    (cov : ∀ z w, out (rotatePair R z) (onDirections R w) = R (out z w)) :
    ∀ᵐ x ∂volume, Reaction.density P out (rotate R u) x = Reaction.density P out u (R x) := by
  have j := outlet_int P u o
  have m := (R.measurePreserving.integrable_comp j.aestronglyMeasurable).mpr j
  apply ae_eq_of_integral_contDiff_smul_eq (outlet_int P (rotate R u) o).locallyIntegrable
    m.locallyIntegrable
  intro g cg sg
  obtain ⟨B,b⟩ := sg.exists_bound_of_continuous cg.continuous
  have k : Measurable (g ∘ R.symm) := cg.continuous.measurable.comp R.symm.continuous.measurable
  have s := test_outlet h o k (B:=B) (fun x => b (R.symm x))
  have w := test_outlet (packed R h) o cg.continuous.measurable b
  have d : (∫ x, Reaction.density P out (rotate R u) x * g x) =
      ∫ x, Reaction.density P out u x * (g ∘ R.symm) x := by
    rw [w,s]
    apply score_covariant
    intro z
    rw [cov_observe R cov]
    simp [Function.comp_def]
  rw [← R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
      (fun x => Reaction.density P out u x * (g ∘ R.symm) x)] at d
  simpa only [Function.comp_apply,R.symm_apply_apply,smul_eq_mul,mul_comm] using d

theorem net_ae (h : Kinetic.Packed P C L u) :
    ∀ᵐ y ∂Species.μ, Reaction.net P (rotate R u) y = Reaction.net P u (y.1,R y.2) := by
  apply all_species_ae
  intro i
  filter_upwards [outlet R h outlet_alpha (cov_alpha R),outlet R h outlet_neutron (cov_neutron R),
    outlet R h outlet_D (fun _ _ => rfl),outlet R h outlet_T (fun _ _ => rfl)] with x a b c d
  simp only [Reaction.net,Reaction.place,a,b,c,d]

theorem physical_ae (h : Kinetic.Packed P C L u) :
    ∀ᵐ y ∂Species.μ, Reaction.physical P (fun x => rotate R u (0,x))
      (fun x => rotate R u (1,x)) y =
      Reaction.physical P (fun x => u (0,x)) (fun x => u (1,x)) (y.1,R y.2) := by
  have m := (physical_fuels P h.fuel le_rfl).net
  have n := (physical_fuels P (packed R h).fuel le_rfl).net
  filter_upwards [n,net_ae R h,(preserving R).quasiMeasurePreserving.ae m] with z a b c
  exact a.symm.trans (b.trans c)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Sheet
