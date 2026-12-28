/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyActualMaxwellCurrent

/-! # Local Maxwell representatives for the physical field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open Average (Spacetime)
open MaxwellGroup MaxwellGroup.Kirchhoff
open Sample Transport
open scoped RealInnerProductSpace ContDiff ENNReal

variable {t T C e L R r : ℝ} {g : SpaceSlots} {D : Set Space} {b h₀ : Space}
    {Y : Space → MaxwellGroup.Fiber} {V : MaxwellGroup.State} {J : ℝ → MaxwellGroup.State}
    {U : Spacetime → Values}

def lastE (V : MaxwellGroup.State) (J : ℝ → MaxwellGroup.State) (t : ℝ) (x : Space) :=
  readE (forced V (fun s => -J s) t x)

def lastB (V : MaxwellGroup.State) (J : ℝ → MaxwellGroup.State) (h₀ : Space) (t : ℝ) (x : Space) :=
  readB (forced V (fun s => -J s) t x) + h₀

def firstB (Y : Space → MaxwellGroup.Fiber) (h₀ : Space) (x : Space) := readB (Y x) + h₀

theorem at_launch (a : FieldData masses (charges e) T L g Y b r V J)
    (p : 0 ≤ T) (z : D ⊆ ball b r) :
    ∀ᵐ x, x ∈ D → V x = Y x := by
  filter_upwards [a.launch] with x hx m
  exact hx (ball_subset_ball (show r ≤ r + 1 + T by linarith) (z m))

theorem integrals (ht : t ∈ Icc 0 T) (k : IsCompact D) (z : D ⊆ ball b r)
    (a : FieldData masses (charges e) T L g Y b r V J)
    (i : Integrable U (tube t D)) (h₀ : Space) :
    Integrals t D (Transport.electric ∘ U) (Transport.magnetic ∘ U)
      0 (firstB Y h₀) (lastE V J t) (lastB V J h₀ t) := by
  have m (v : MaxwellGroup.State) : IntegrableOn (⇑v) D :=
    ((Lp.memLp v).locallyIntegrable (by norm_num)).integrableOn_isCompact k
  have l : IntegrableOn (fun _ => h₀) D := integrableOn_const k.measure_ne_top
  have g₀ : IntegrableOn Y D :=
    (m V).congr ((ae_restrict_iff' k.measurableSet).mpr (at_launch a (ht.1.trans ht.2) z))
  let w := forced V (fun s => -J s) t
  exact ⟨Transport.electric.integrable_comp i,Transport.magnetic.integrable_comp i,
    integrable_zero _ _ _, (readB.integrable_comp g₀).add l,readE.integrable_comp (m w),
    (readB.integrable_comp (m w)).add l⟩

theorem local_evolution (ht : t ∈ Icc 0 T)
    (a : FieldData masses (charges e) T L g Y b r V J) {u w : MaxwellGroup.State}
    (d : Graph u w) :
    forced (V + u) (fun s => -J s + -w) t = forced V (fun s => -J s) t + u :=
  stationary_add d V ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
    (a.timeInt.mono_set (Ioc_subset_Ioc_right ht.2)).neg)

theorem matches_data (ht : t ∈ Icc 0 T) (z : D ⊆ ball b r)
    (a : FieldData masses (charges e) T L g Y b r V J)
    (o : Lab.FieldOn T L e g Y (fun _ => h₀) b r U) :
    ∀ᵐ s ∂volume.restrict (Ioc 0 t), ∀ᵐ x, x ∈ D →
      U (WithLp.toLp 2 (s,x)) = Transport.pair (forced V (fun y => -J y) s) (fun _ => h₀) x ∧
      J s x = sourceMoment masses (charges e) L g s x := by
  have m := Measure.restrict_mono (Ioc_subset_Ioc_right (b := (0:ℝ)) ht.2)
    (le_refl (volume : Measure ℝ))
  filter_upwards [ae_mono m (o.compatible a le_rfl),ae_mono m a.current] with s hs l
  filter_upwards [hs,l] with x hx g₁ i
  have b₁ := z i
  have b₂ : x ∈ ball b (r+1+T+1) := ball_subset_ball (by linarith [ht.1,ht.2]) b₁
  exact ⟨hx b₁ b₁,g₁.trans (indicator_of_mem b₂ _)⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
