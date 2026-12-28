/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCrossLocality

/-! # Gross light crossing from the actual backward rays -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Device


variable {tol : ℝ}

variable {τ b c ε : ℝ} {d : Device τ b}

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}

variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 ε
      (MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}

open Conduction

open Grey Bath
variable {ρ M t χ : ℝ} {G : Space → ℝ}



variable {D : Set Space} {A : ℝ}

def directed {W : Set Space} {a : Preparation} {c : ℝ} (s : SI.System W) (x : Zone a c 1)
    (χ t : ℝ) (D : Set Space) (lit out : Bool) :=
  ∫ n, Aperture.oneWay D (fun z => ∫ u in (0:ℝ)..t,
    (if lit then localIntensity else coldIntensity) s x χ u z (velocity n))
      (velocity n) out ∂isotropic

/-- All sufficiently small strips use only the measured tube.
The extensions of the coefficient field cannot alter either reading. -/
theorem Record.directed_eq (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G) (pχ : 0 < χ)
    (w : ControlVolume ρ D A) (big : 1 ≤ SI.light*Λ)
    (ht : t ∈ Icc (0:ℝ) 10) (lit out : Bool) :
    let T := Dilation.back (SI.light*Λ) ⁻¹' D
    let q := if lit then Grey.source x.control χ 0 else 0
    directed r.system x χ t T lit out =
      (medium x.control pχ env.continuous).grossFlux T q t out := by
  intro T q
  obtain ⟨_,_,reg,_⟩ := w.located env.cone.outer.radius big
  have h : frontier T ⊆ axisTube (ρ/2) Λ := by
    refine frontier_subset_closure.trans ((closure_minimal (preimage_mono subset_closure)
      (isClosed_closure.preimage ?_)).trans (preimage_mono w.outer))
    unfold Dilation.back
    fun_prop
  apply integral_congr_ae
  filter_upwards with n
  apply Aperture.oneWay_congr reg env.cone.inner.op h
  intro z hz
  unfold Medium.rayFluence Medium.fluence
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  intro u hu
  have i : u ∈ Icc (0:ℝ) 10 := ⟨hu.1,hu.2.trans ht.2⟩
  have v := (velocity_norm n).le
  cases lit
  · exact (rec.cold_intensity env pχ i hz v).symm
  exact (rec.local_grey env pχ i hz v).symm

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
