/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyCurrentCut

/-! # Light identities for the signed difference of two local solutions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Maxwell

variable {t R L : ℝ} {a : Space} {D : Set Space}
    {X Y J G : Spacetime → Space} {ρ : Spacetime → ℝ}
    {A B U V : Space → Space} {φ : ℝ × Space → ℝ} {k : Space → ℝ}

variable {m q : Fin 6 → ℝ} {F : Fin 6 → XP → ℝ}
    {p : Retarded.Profile} {b : Symbol}

variable {X' Y' J' : Spacetime → Space} {ρ' : Spacetime → ℝ}
    {A' B' U' V' : Space → Space} {F' : Fin 6 → XP → ℝ} {χ : Space → ℝ}

open Rel.Kernel.Local.Reaction

variable {Q Q' : Slots ℝ} {M M' : Slots Space} {rate : Fin 6 → ℝ → ℝ}
    {init : Space → Cell}

structure Solution (t L : ℝ) (D : Set Space) (m q : Fin 6 → ℝ)
    (F : Slots ℝ) (X Y : Spacetime → Space) (A B U V : Space → Space) : Prop where
  finite : FinitePhase t L D F
  fields : Integrals t D X Y A B U V
  laws : Laws t D X Y (currentOf m q L F) (densityOf q L F) A B U V

structure Agreement (t L : ℝ) (D : Set Space) (χ : Space → ℝ)
    (F : Slots ℝ) (X Y : Spacetime → Space) (A B : Space → Space) : Prop where
  electric : ∀ᵐ x ∂tube t D, Outside χ X x
  magnetic : ∀ᵐ x ∂tube t D, Outside χ Y x
  startE : trim χ A =ᵐ[volume.restrict D] 0
  startB : trim χ B =ᵐ[volume.restrict D] 0
  phase : ∀ i, ∀ᵐ y ∂phaseMeasure t L D, F i y ≠ 0 → fderiv ℝ χ y.1.snd = 0

variable (c : IsCompact D) (pt : 0 ≤ t) (pm : ∀ i, 0 < m i)
    (h : ContDiff ℝ ∞ χ)
    (u : Solution t L D m q F X Y A B U V)
    (v : Solution t L D m q F' X' Y' A' B' U' V')
    (z : Agreement t L D χ (F-F') (X-X') (Y-Y') (A-A') (B-B'))

include c pt pm h u v z

theorem Solution.difference :
    Laws t D (cut χ (X-X')) (cut χ (Y-Y'))
      (currentOf m q L (restrictSlots χ (F-F'))) (densityOf q L (restrictSlots χ (F-F')))
      0 0 (trim χ (U-U')) (trim χ (V-V')) := by
  have g := (u.laws.sub v.laws c pt u.fields v.fields (current_int u.finite pm q)
    (current_int v.finite pm q) (density_int u.finite q) (density_int v.finite q)).cutoff h
    z.electric z.magnetic
  rw [current_cut,density_cut]
  exact ⟨g.ampere.exchange c pt (cut_ae χ (current_sub u.finite v.finite pm q)) z.startE,
    g.faraday.exchange c pt (EventuallyEq.rfl) z.startB,
    g.charge.exchange (cut_ae χ (density_sub u.finite v.finite q)),g.magnetic⟩

omit pt pm u v z in
theorem trim_int (s : closedBall a (R+t) ⊆ D) (p : 0 ≤ t) (b : IntegrableOn U D) :
    IntegrableOn (trim χ U) (ball a R) := by
  obtain ⟨M,m⟩ := c.exists_bound_of_continuousOn h.continuous.continuousOn
  have l : IntegrableOn (trim χ U) D :=
    b.bdd_smul M h.continuous.aestronglyMeasurable ((ae_restrict_mem c.measurableSet).mono m)
  exact l.mono_set ((ball_subset_closedBall.trans
    (closedBall_subset_closedBall (le_add_of_nonneg_right p))).trans s)

theorem Solution.both (s : closedBall a (R+t) ⊆ D)
    (i : TensorLaw t L D m rate F Q M χ init) (j : TensorLaw t L D m rate F' Q' M' χ init)
    (f : FinitePhase t L D (restrictSlots χ (F-F'))) :
    Both t L a R D m q rate (restrictSlots χ (F-F')) (restrictSlots χ (Q-Q'))
      (restrictSlots χ (M-M')) (trim χ (U-U')) (trim χ (V-V')) := by
  refine Laws.both c s f pm
    (cut_integrable c h.continuous (u.fields.ele.sub v.fields.ele))
    (cut_integrable c h.continuous (u.fields.mag.sub v.fields.mag))
    (Solution.difference c pt pm h u v z)
    (trim_int c h s pt (u.fields.lastE.sub v.fields.lastE))
    (trim_int c h s pt (u.fields.lastB.sub v.fields.lastB)) ?_
  intro b sb sn k ck _ sk _
  refine i.balance j (h.of_le (by simp)) c ?_ pm sb sn
    (ball_subset_closedBall.trans s) (ck.of_le (by simp)) sk
  intro l
  filter_upwards [z.phase l] with y hy
  exact fun n => hy (sub_ne_zero.mpr n)

end Maxwell

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
