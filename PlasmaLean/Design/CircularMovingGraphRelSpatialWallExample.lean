/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialWallPulse

/-! # A coupled two-patch witness with retarded radiative loading -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}


variable {Λ : ℝ} {s : Sensors}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ}

open Pulse PhaseData Spatial Cuts

variable {ε C : ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ}

open PlasmaLean.Contract

/-- The incident integrand itself vanishes almost everywhere on each
retarded source ball. The zero integral therefore involves no convention
for nonintegrable data. -/
theorem MeteredRun.dark {u t : ℝ} (a : ¬ r.arrival t) (hu : u ∈ Icc (0:ℝ) t)
    {w : Space} (hw : w ∈ frontier (Dilation.back (SI.light*Λ) ⁻¹' W))
    (K : Space → ℝ) :
    let f := fun z => K z * r.input.powers.rad u z
    let D := closedBall w (SI.light*(t-u))
    f =ᵐ[volume.restrict D] 0 ∧ IntegrableOn f D := by
  intro f D
  have e : ∀ᵐ z ∂volume, r.input.powers.rad u z ≠ 0 → z ∈ r.origins u :=
    origin_of_activity fun _ k => Or.inr (Or.inr (Or.inr (Or.inl k)))
  have h : f =ᵐ[volume.restrict D] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall,ae_restrict_of_ae e] with z hz j
    have b : r.input.powers.rad u z = 0 := by
      by_contra d
      exact a ⟨u,hu,z,j d,w,hw,mem_closedBall.mp hz⟩
    exact mul_eq_zero_of_right _ b
  exact ⟨h,integrable_zero _ _ _ |>.congr h.symm⟩

/-- A synthetic test fixture with positive area, heat capacities and
thermal coupling between an exposed patch and a shielded patch. -/
def WallNetwork.pair : WallNetwork (Fin 2) where
  capacity i := if i = 0 then 2 else 3
  area _ := 1
  link i j := if i = j then 0 else 1
  heat _ := by split <;> norm_num
  size _ := zero_lt_one
  passive _ _ := by split <;> norm_num
  symmetric _ _ := by simp [eq_comm]

/-- A nonempty passive two-patch realization. Only the first patch is
exposed to the radiation channel. Any external electrical draw is retained. -/
theorem MeteredRun.Passive.two_patch {draw : ℝ≥0} {h : PulseHistory 10}
    (k : r.Passive draw h) (K : ℝ → ℝ → Space → ℝ) :
    ∃ w ∈ frontier (Dilation.back (SI.light*Λ) ⁻¹' W),
    let q := retardedFlux (fun _ : Fin 2 => w) (fun i => if i = 0 then K else 0)
      r.input.powers.rad
    ∃ T, WallNetwork.pair.Dynamics q T ∧
      (∀ i t, t ∈ Icc (0:ℝ) 10 → T i t = 300 ∧ q i t = 0) ∧
      (WallNetwork.plant q T draw).Safe ∧ Operation.PlantReadings (WallNetwork.plant q T draw) h := by
  obtain ⟨w,hw⟩ := k.2.1
  refine ⟨w,hw,?_⟩
  have d := r.radiation_flux (fun _ : Fin 2 => hw) (fun i => if i = 0 then K else 0)
  obtain ⟨⟨T,m⟩,all⟩ := k.2.2.2 WallNetwork.pair _ d
  exact ⟨T,m,all T m⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
