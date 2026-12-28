/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyPlaneMaxwellCurrent

/-! # Distributional Maxwell equations of the actual planar signal -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Plane
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Column Column.Change Column.Sheet Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open Average (Spacetime)
open Cone (Tangent)
open scoped RealInnerProductSpace ContDiff ENNReal

variable {t : ℝ} {K : Set Space} {E B E' B' J : Spacetime → Space} {ρ : Spacetime → ℝ}
  {E₀ B₀ Eₜ Bₜ E'ₜ B'ₜ : Space → Space}

theorem congr_laws (h : Laws t K E B J ρ E₀ B₀ Eₜ Bₜ)
    (a : ∀ᵐ x ∂volume.restrict (sectionSet t K), E x = E' x ∧ B x = B' x)
    (b : ∀ᵐ x, Eₜ x = E'ₜ x ∧ Bₜ x = B'ₜ x) :
    Laws t K E' B' J ρ E₀ B₀ E'ₜ B'ₜ := by
  constructor
  · intro φ c e
    refine Eq.trans ?_ ((h.ampere φ c e).trans ?_)
    · refine congrArg (· - face E₀ e φ 0) (integral_congr_ae ?_)
      filter_upwards [b] with y hy
      rw [hy.1]
    apply integral_congr_ae
    filter_upwards [a] with x hx
    rw [response,response,hx.1,hx.2]
  · intro φ c e
    refine Eq.trans ?_ ((h.faraday φ c e).trans ?_)
    · refine congrArg (· - face B₀ e φ 0) (integral_congr_ae ?_)
      filter_upwards [b] with y hy
      rw [hy.2]
    apply integral_congr_ae
    filter_upwards [a] with x hx
    rw [response,response,Pi.neg_apply,Pi.neg_apply,hx.1,hx.2]
  · intro φ c
    rw [← h.charge φ c]
    apply integral_congr_ae
    filter_upwards [a] with x hx
    rw [gauss,gauss,hx.1]
  intro φ c
  rw [← h.magnetic φ c]
  apply integral_congr_ae
  filter_upwards [a] with x hx
  rw [gauss,gauss,hx.2]

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

variable (c : Coordinates)

theorem lifted_identified (ht : t ≤ T) (K : Set Space) :
    ∀ᵐ x ∂volume.restrict (sectionSet t K),
      lift c (Line.electric H (normalCurrent r)) x = lift c (signalE r) x ∧
      lift c (Line.magnetic H (normalCurrent r)) x = lift c (signalB r) x := by
  have h := c.normal_ae (identified r ht)
  have l : sectionSet t K ⊆ Pulse.slab t := fun _ y => y.1
  filter_upwards [h.filter_mono (ae_mono (Measure.restrict_mono l le_rfl))] with x hx
  exact ⟨congrArg c.O.symm hx.1,congrArg c.O.symm hx.2⟩

theorem signals (ht : t ∈ Icc 0 T) (k : IsCompact K) :
    Laws t K (lift c (signalE r)) (lift c (signalB r))
      (currentOf masses (charges e) L (phases r c)) (densityOf (charges e) L (phases r c))
      0 (trace c H)
      (trace c (fun z => Line.electric H (normalCurrent r) (t,z)))
      (trace c (fun z => Line.magnetic H (normalCurrent r) (t,z))) :=
  congr_laws (actual r c ht k) (lifted_identified r c ht.2 _) (ae_of_all _ (fun _ => ⟨rfl,rfl⟩))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Plane
