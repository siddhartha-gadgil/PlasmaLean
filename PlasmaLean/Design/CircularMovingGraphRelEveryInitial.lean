/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEveryLocal
public import PlasmaLean.Design.CircularMovingGraphRelColumnInventoryProbe
public import PlasmaLean.Design.CircularMovingGraphRelOperationLocal
public import PlasmaLean.Design.CircularMovingGraphRelRetardedCompleteRun

/-! # Initial particle traces on each physical plasma zone -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open GraphMetric.Cuts Sample
namespace Every

variable {b : Calibrated} {P : Parameters} {rate : Fin 6 → ℝ → ℝ}
    {L R M e t D : ℝ} {g : Fin 6 → Spacetime → Space → ℝ} {x₀ : Total}
    {U : MaxwellGroup.State} {H : Space → Space} {J : ℝ → MaxwellGroup.State}
    {u : ℝ → Space → Cell} {a : Space → ℝ}


/-- Compact momentum sensors separate the initial cell law. -/
theorem launch_eq (p : Traces b P masses (charges e) rate 10 L R M g x₀ U H J u) :
    ∀ᵐ x, u 0 x = atPoint x₀ x := by
  apply separate
  intro d
  have m : Integrable (fun x => d.read (atPoint x₀ x)) := by
    obtain ⟨C,_,h⟩ := d.bounded
    have j := (L1.integrable_coeFn x₀).mul_bdd
      (d.meas.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun y => h y.2)
    apply j.integral_prod_left.congr
    filter_upwards [RelFiber.curry_ae ENNReal.one_ne_top x₀] with x c
    apply integral_congr_ae
    filter_upwards [c] with y l
    exact congrArg (· * d.weight y) l.symm
  apply ae_eq_of_integral_contDiff_smul_eq (read_int p d 0).locallyIntegrable m.locallyIntegrable
  intro a ca ka
  obtain ⟨φ,j,k,h⟩ := d.test ca ka
  have z : (0:ℝ) ∈ Icc 0 10 := by simp
  have l := p.trace 0 z φ j k
  rw [kineticRHS,intervalIntegral.integral_same,
    show angularLimit 0 L g φ rate = 0 from by simp [angularLimit,region,slab],
    FieldData.streamField,intervalIntegral.integral_same,zero_add,add_zero,add_zero] at l
  have i := pairing (t:=0) (L1.integrable_coeFn x₀) (atPoint x₀)
    (RelFiber.curry_ae ENNReal.one_ne_top x₀) j
  simpa only [h _ z,smul_eq_mul] using l.trans i.symm

end Every
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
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


open Pulse
variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₀ C₁ : ℝ}


open Pulse.Spatial
variable {s : Sensors} {ε Λ D G K₀ : ℝ} {u : ℝ → Space → Cell}

/-- The launch has the prescribed velocity law in both plasma regions
and zero mass outside. -/
theorem CompleteRun.initial_piece
    (w : CompleteRun v H x y e 10 (by norm_num) P P₀ R N Q L s rate Λ)
    (p : Every.Traces a.p P masses (charges e) rate 10 L (Λ*R+10) (P.A+10*N)
      w.g (w.run 0).w (w.run 0).u₀ (H ∘ Dilation.back Λ) w.J u) :
    ∀ᵐ z ∂volume, Operation.LocalPiece u x y (Dilation.back Λ ⁻¹' PhaseData.core v.R v.z)
      (Dilation.back Λ ⁻¹' PhaseData.core v.S v.w) 0 z := by
  filter_upwards [Every.launch_eq p,RelFiber.curry_ae ENNReal.one_ne_top (w.run 0).w,
    Measure.ae_ae_of_ae_prod (w.run 0).initial.2.1] with z l k r
  rw [Operation.LocalPiece,l]
  refine ⟨fun a => ?_,fun a b => ?_,fun a => ?_⟩
  · rw [Column.Inventory.initial _ e (by norm_num)]
    apply Lp.ext
    refine EventuallyEq.trans k (EventuallyEq.trans ?_ (Column.seedCell_ae _).symm)
    exact r.mono fun _ j => j.1 a
  · rw [Column.Inventory.initial _ e (by norm_num)]
    apply Lp.ext
    refine EventuallyEq.trans k (EventuallyEq.trans ?_ (Column.seedCell_ae _).symm)
    exact r.mono fun _ j => by simpa only [one_mul,initialSeed] using j.2.1 ⟨a,b⟩
  · apply Lp.ext
    refine EventuallyEq.trans k (EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm)
    exact r.mono fun _ j => j.2.2 a

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
