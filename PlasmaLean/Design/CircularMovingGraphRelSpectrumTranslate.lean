/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumPatch

/-! # Velocity moments on translated patches -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open Average (Spacetime BoundedBox Channel)

def translate (c : Space) : XP → XP := Prod.map (move c) id

theorem mp (c : Space) (L : ℝ) : MeasurePreserving (translate c)
    (volume.prod (Average.ν L)) (volume.prod (Average.ν L)) :=
  (measurePreserving_add_right volume (offset c)).prod (MeasurePreserving.id _)

theorem emb (c : Space) : MeasurableEmbedding (translate c) :=
  (Homeomorph.addRight (offset c)).measurableEmbedding.prodMap MeasurableEmbedding.id

theorem shift_eval (c : Space) (b : Spacetime → ℂ) (z : XP) :
    shift c b (translate c z).1 = b z.1 := by simp [shift,translate,move]

theorem shift_deriv (c : Space) {b : Spacetime → ℂ} (d : ContDiff ℝ ∞ b) (z : XP) :
    fderiv ℝ (shift c b) (translate c z).1 = fderiv ℝ b z.1 := by
  have u := ((d.differentiable (by simp) _).hasFDerivAt.comp (z.1 + offset c)
    ((hasFDerivAt_id _).sub_const (offset c))).fderiv
  unfold shift
  simpa [translate,move,Function.comp_def] using u

theorem moved_law (c : Space) {T L δ : ℝ} {φ : Space → ℝ} {v : Space → Spacetime}
    {F : XP → ℂ} {a : Channel → XP → ℂ} {ρ : ℝ → ℝ}
    (h : Average.InteriorLaw (slab T) L φ v F a ρ δ) :
    Average.InteriorLaw (slab T) L φ v (F ∘ translate c) (fun j => a j ∘ translate c) ρ δ := by
  intro b d k s ψ j t
  have e := h (shift c b) (shift_smooth c d) (shift_compact c k) (shift_sub c s) ψ j t
  have eq (g : XP → ℂ) :
      (∫ w, g w ∂volume.prod (Average.ν L)) =
      ∫ w, g (translate c w) ∂volume.prod (Average.ν L) := ((mp c L).integral_comp (emb c) g).symm
  rw [eq] at e
  refine Eq.trans ?_ (e.trans ?_)
  · simp only [Function.comp_apply,shift_deriv c d]
    rfl
  apply Finset.sum_congr rfl
  intro l _
  rw [eq]
  simp only [shift_eval,Function.comp_apply]
  rfl

theorem moved_square (c : Space) {χ : Spacetime → ℂ} {P C : ℝ} {f : XP → ℂ}
    (b : SquareBound P C (Average.localize (shift c χ) f)) :
    SquareBound P C (Average.localize χ (f ∘ translate c)) := by
  have eq : Average.localize χ (f ∘ translate c) =
      Average.localize (shift c χ) f ∘ translate c := by
    ext z
    simp [Average.localize,shift_eval]
  rw [eq]
  refine ⟨b.meas.comp (mp c P).measurable,(mp c P).integrable_comp_of_integrable b.int,
    b.sq.comp_measurePreserving (mp c P),?_⟩
  exact ((mp c P).integral_comp (emb c)
    (fun z => ‖Average.localize (shift c χ) f z‖^2)).trans_le b.bound

theorem moved_box (c : Space) {χ : Spacetime → ℂ} {P C : ℝ} {f : XP → ℂ}
    (b : BoundedBox (shift c χ) P C f) :
    BoundedBox χ P C (f ∘ translate c) := by
  refine ⟨b.1.comp (mp c P).measurable,?_⟩
  filter_upwards [(mp c P).quasiMeasurePreserving.ae b.2] with z e
  intro h
  apply e
  refine ⟨?_,h.2⟩
  have j : χ = shift c χ ∘ move c := by ext; simp [shift,move]
  exact tsupport_comp_subset_preimage (shift c χ) (continuous_id.add continuous_const)
    (show z.1 ∈ tsupport (shift c χ ∘ move c) from j ▸ h.1)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
