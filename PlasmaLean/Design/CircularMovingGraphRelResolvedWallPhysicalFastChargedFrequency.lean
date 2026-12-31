/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFitted
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastChargedPrice
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastChargedStrong

/-! # A scale-explicit strong estimate for the five charged species -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Charged

/-- The angular frequency needed to reach accuracy proportional to η
is controlled by the L² size A of the trial's streaming derivative.
The layer s may be as short as η/A, with threshold proportional to s⁻².
The field bound, the initial waiting restriction and the constants are
chosen before varying the trial or any of the six scattering rates. -/
theorem Controlled.frequency (f : Controlled d L hi)
    (h : Chamber d L hi) (y : Isotropic d L hi Y) :
    ∃ C : ℝ, ∃ H > (0:ℝ), ∃ D ≥ (1:ℝ), ∃ B > (0:ℝ),
    ∀ {s η A P : ℝ} {χ : Weight}, 0 < s → s*D ≤ 1 → s ≤ η → s*A ≤ η →
    LocalError d L hi η χ → Diffusive.DragPrice χ (Spatial.chargeUnit ε) C 10 A P →
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    (∀ i, i ≠ 5 → max H ((s^2)⁻¹ * max b.Rₘ P ^ 3) ≤ α i) →
    ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc s (10:ℝ), ∃ F : Species.Phase → ℝ,
      Bound ((Mild.marked slots).indicator (F - ⇑(Y t))) (η*B) ∧
      ∀ᵐ x, ∀ᵐ z ∂Species.μ, F (x,z) = r.cells t x z := by
  obtain ⟨C,H,h₀,j⟩ := f
  obtain ⟨K,k,g⟩ := Angular.cost (q:=charges (Spatial.chargeUnit ε)) (T:=10)
    (ρ:=b.P.loss+shift b.P) (M:=b.P.A) (N:=b.N) (P:=b.Q)
    (lift (Lift.physical L (Sensors.radial _ b.box F hi) v.a.p b.P))
  obtain ⟨V,v,d₁⟩ := spin_advect d.profile.data C
  obtain ⟨Q,q,approx⟩ := h.track y
  let U := Diffusive.LaunchPrice x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) K V
  let J₁ := max (2*Q) U
  have l : 1 ≤ J₁ := (show 1 ≤ 2*Q by linarith).trans (le_max_left ..)
  have a₀ : 0 < J₁ := zero_lt_one.trans_le l
  have b₀ : 0 < Q := zero_lt_one.trans_le q
  refine ⟨C,H,h₀,max 1 (4*K),le_max_left _ _,J₁ * factor₂ K 10 + Q,
    by unfold factor₂; positivity,?_⟩
  intro s η A P χ p m o ld v₀ z α n a u r t ht
  have u' : s ≤ 1 := (le_mul_of_one_le_right p.le (le_max_left ..)).trans m
  have s₀ : 4*s*K ≤ 1 := by
    have u := (mul_le_mul_of_nonneg_left (le_max_right ..) p.le).trans m
    linarith only [u]
  have o₀ := p.trans_le o
  have q₀ : s < 10 := lt_of_le_of_lt u' (by norm_num)
  have l₂ : η ≤ η * J₁ := le_mul_of_one_le_right o₀.le l
  have l₃ : (η+s)*Q ≤ η * J₁ := by
    calc
      _ ≤ (η+η)*Q := mul_le_mul_of_nonneg_right (by gcongr) b₀.le
      _ = η * (2*Q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left ..) o₀.le
  have l₄ : s * U ≤ η * J₁ :=
    (mul_le_mul_of_nonneg_left (le_max_right ..) p.le).trans
      (mul_le_mul_of_nonneg_right o a₀.le)
  have i : Independent (gainFor b hi) := independent b hi
  obtain ⟨src⟩ := b.source F hi
  have init := (approx o₀ v₀ s ⟨p.le,q₀.le⟩).2.mono l₃
  have fields := j α n (fun i l => (le_max_left ..).trans (a i l)) r.evolution
  obtain ⟨c,z₀,tr,err⟩ := v₀
  have test := Diffusive.compare d.profile.data (substituted (fun i _ => n i))
    (Λ*b.R) (by norm_num : (0:ℝ) ≤ 10) g k d₁ v ⟨p,q₀.le⟩ u' s₀ (trial c)
    (fun u h => by rw [density c]; exact erase_truncated (tr u h))
    (price z) (fun b u h => (i.residual c src b u (err src u h)).mono l₂)
    (after_layer init) (ld.trans l₂) l₄
    (substituted (fun i l => (le_max_right ..).trans (a i l)))
  have lim : Tendsto r.evolution.ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨r.evolution.thin,Eventually.of_forall r.evolution.pos⟩
  have m₁ : ∀ᶠ j in atTop, ∀ t ∈ Icc s (10:ℝ),
      Bound ((Mild.marked slots).indicator (Angular.discrepancy (r.evolution.run j).f χ t))
        ((η*J₁) * factor₂ K 10) := by
    filter_upwards [fields,lim.eventually test] with j e a t ht
    have q := i.pulse rfl (measurable (replace α)) (rates α) (r.evolution.run j).full
    have l := a q (start_eq d.profile.data.law) e.1
      (fun u l => erase_truncated (e.2 u l)) t ht
    exact l.congr (discrepancy _ _ _)
  obtain ⟨f,g,l⟩ := r.transfer_charged slots c p q₀ n m₁ t ht
  have j' : LocalError d L hi η χ := ⟨c,z₀,tr,err⟩
  refine ⟨f,(combine g (approx o₀ j' t ⟨p.le.trans ht.1,ht.2⟩).1).mono ?_,l⟩
  exact le_of_eq (by ring)

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
