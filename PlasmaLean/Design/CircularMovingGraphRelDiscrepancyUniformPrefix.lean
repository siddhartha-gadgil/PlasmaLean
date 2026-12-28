/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyUniformTail
public import PlasmaLean.Design.CircularMovingGraphRelCapStopPulse

/-! # Transferring actual pulse data to observed law hypotheses -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
open Fields MeasureTheory Set Filter Topology Metric Planar Column Sheet Discrepancy.Comparison Lateral
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

open Sample Spatial
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    {φ χ : Weight}

theorem Observed.of_pulse {t A : ℝ} {X : Set Space} {Y : Fin 6 → Spacetime → Space → ℝ}
    (r : Pulse a h m pm k p D δ R x₀ u₀ u f) (pd : 0 < δ)
    (pt : 0 ≤ t) (lt : t ≤ T) (b : Space)
    (v : ∀ s ∈ Icc 0 t, ∀ x, x-b ∈ X →
      ‖(E k p u).val s x‖ ≤ A ∧ ‖(B k p D u).val s x‖ ≤ A)
    (rep : ∀ i, Represents T i f (Function.uncurry (Y i))) :
    Observed q m pm h A t ρ M N X (fun i x => Y i (move b x)) := by
  refine ⟨b,δ,P,R,G,a.prefix lt,k,pt,D,x₀,u₀,prefixHistory lt u,f,r.prefix pt lt,pd,?_,
    ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right lt) le_rfl) (read_rep b rep)⟩
  intro s hs x hx
  rw [prefix_E (k:=k) (p:=p) lt u hs,prefix_B (k:=k) (p:=p) (D:=D) lt u hs]
  exact v s hs x hx

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
