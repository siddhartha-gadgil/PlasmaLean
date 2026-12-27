/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTraceWeak

/-! # Renormalizing mild L¹ solutions along characteristics -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace Spatial
open Average (V)
variable {φ ψ a : Base → ℝ} {b : Base → Grad} {x : Space} {T : ℝ}
  {w : Fin 6 → Space → ℝ} {m q : Fin 6 → ℝ} {D H : Flight.Field}
  {Y Z : ℝ → Total} {U G : Base → ℝ} {F : Base → Space}

theorem cyl_mul {f g : Base → ℝ} (i : Integrable f (Lateral.cylinder x T)) (c : Continuous g) :
    Integrable (fun q => f q * g q) (Lateral.cylinder x T) :=
  by
  simp_rw [mul_comm (f _)]
  exact cyl_int (g:=fun q => (g q) • ContinuousLinearMap.id ℝ ℝ) i
    (c.smul continuous_const)

theorem Localized.law (r : Localized m q D H Y Z T w) (pm : ∀ i, 0 < m i)
    (g : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ y, Project m q D H w Y Z U F G t y)
    (iu : Integrable U (Lateral.cylinder x T)) (iv : Integrable F (Lateral.cylinder x T))
    (ig : Integrable G (Lateral.cylinder x T)) :
    Lateral.Law x T U F (fun y => density w (slice (Y 0) y)) G := by
  intro φ a b d ca cb pos t0 z
  have j : Partials φ a b := ⟨d,ca,cb⟩
  obtain ⟨ψ,c,k,e⟩ := j.truncate r.positive z
  have v : Test (tensor ψ w) :=
    ⟨fun i => (tensor_cont c r.smooth i).continuous,tensor_compact k r.supp⟩
  have l := stream_test m q D H (tensor_cont c r.smooth) (tensor_compact k r.supp) pm
  have i := (cyl_mul iu ca).add (cyl_int iv cb)
  have o := cyl_mul ig j.smooth.continuous
  have ctr := v.continuous_moment r.source
  have ctm := l.continuous_moment r.mass
  have eq : (∫ y in (0:ℝ)..T, moment (tensor ψ w) y (Z y)) +
      (∫ y in (0:ℝ)..T, moment (stream m q D H (tensor ψ w)) y (Y y)) =
      (∫ y, G y * φ y ∂Lateral.cylinder x T) +
      (∫ y, U y * a y + b y (F y) ∂Lateral.cylinder x T) := by
    erw [← intervalIntegral.integral_add (ctr.intervalIntegrable ..) (ctm.intervalIntegrable ..),
      intervalIntegral.integral_of_le r.positive,← integral_add o i, integral_prod_symm _ (o.add i)]
    apply integral_congr_ae
    filter_upwards [g,ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (show ∀ᵐ y : ℝ, y ≠ T by simp [ae_iff])] with t h u nt
    exact project_pair ⟨u.1,lt_of_le_of_ne u.2 nt⟩ h j e z r.smooth v l
  have y := r.inequality ψ c k fun y s hs => (e y s hs).symm ▸ pos y s hs
  have term : moment (tensor ψ w) T (Y T) = 0 := by
    simp [moment,eval,tensor,e _ T (right_mem_Icc.mpr r.positive),t0]
  rw [term,add_assoc,eq,initial_eval v e z r.positive] at y
  refine ⟨i.neg,?_⟩
  dsimp only
  rw [integral_neg]
  linarith

end Spatial

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
