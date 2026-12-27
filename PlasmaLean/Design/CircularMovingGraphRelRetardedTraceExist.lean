/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTraceRepresentative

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

theorem Localized.exists_project (r : Localized m q D H Y Z T w) (pm : ∀ i, 0 < m i) :
    ∃ (U : Base → ℝ) (F : Base → Space) (G : Base → ℝ),
      Measurable U ∧ Measurable F ∧ Measurable G ∧
      Integrable U ∧ Integrable F ∧ Integrable G ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ y, Project m q D H w Y Z U F G t y := by
  obtain ⟨y,cy,iy,ey⟩ := representative r.mass T
  obtain ⟨z,cz,iz,ez⟩ := representative r.source T
  obtain ⟨cw,C,c⟩ := weight_bounded r.smooth r.supp
  obtain ⟨cs,s⟩ := speed_bounded pm
  obtain ⟨cd,B,b⟩ := drift_bounded m q pm D H r.smooth r.supp
  let U₀ := fun q : Combined => y q * Spatial.mass w q.2
  let F₀ := fun q : Combined => U₀ q • speed m q.2
  let G₀ := fun u : Combined => z u * Spatial.mass w u.2 + y u * drift m q D H w u
  have cw' : Measurable (fun z : Combined => Spatial.mass w z.2) := cw.measurable.comp (measurable_snd (α:=Base))
  have mu : Measurable U₀ := cy.mul cw'
  have mf : Measurable F₀ := mu.smul (cs.measurable.comp measurable_snd)
  have mg : Measurable G₀ := (cz.mul cw').add (cy.mul cd.measurable)
  have iu : Integrable U₀ full := iy.mul_bdd cw'.aestronglyMeasurable
    (ae_of_all _ fun u => c u.2)
  have iv : Integrable F₀ full := iu.smul_bdd 1 (cs.measurable.comp measurable_snd).aestronglyMeasurable
    (ae_of_all _ fun u => s u.2)
  have ig : Integrable G₀ full :=
    (iz.mul_bdd cw'.aestronglyMeasurable (ae_of_all _ fun u => c u.2)).add
      (iy.mul_bdd cd.aestronglyMeasurable (ae_of_all _ b))
  refine ⟨fun u => ∫ p, U₀ (u,p) ∂Species.μ,fun u => ∫ p, F₀ (u,p) ∂Species.μ,
    fun u => ∫ p, G₀ (u,p) ∂Species.μ,
    (mu.stronglyMeasurable.integral_prod_right').measurable,
    (mf.stronglyMeasurable.integral_prod_right').measurable,
    (mg.stronglyMeasurable.integral_prod_right').measurable,
    iu.integral_prod_left,iv.integral_prod_left,ig.integral_prod_left,?_⟩
  filter_upwards [ey,ez,ae_roll iu.prod_right_ae T,ae_roll iv.prod_right_ae T,
    ae_roll ig.prod_right_ae T] with t ht jt kt lt rt
  filter_upwards [ht,jt,kt,lt,rt] with x hx jx kx lx rx
  have u : (fun p => U₀ ((x,t),p)) =ᵐ[Species.μ] (fun p => slice (Y t) x p * Spatial.mass w p) := by
    filter_upwards [hx] with p hp
    rw [← hp]
  have v : (fun p => F₀ ((x,t),p)) =ᵐ[Species.μ] current m w (slice (Y t) x) := by
    filter_upwards [u] with p hp
    exact congrArg (fun a => a • speed m p) hp
  have a : (fun p => G₀ ((x,t),p)) =ᵐ[Species.μ]
      defect m q D H w (slice (Y t) x) (slice (Z t) x) t x := by
    filter_upwards [hx,jx] with p hp jp
    simp only [defect,← hp,← jp]
    rfl
  exact ⟨kx.congr u,lx.congr v,rx.congr a,integral_congr_ae u,
    integral_congr_ae v,integral_congr_ae a⟩

end Spatial

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
