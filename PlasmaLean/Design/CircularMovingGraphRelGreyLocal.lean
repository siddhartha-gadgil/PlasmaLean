/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGreyBudget
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticEnvelope

/-! # A local intensity independent of the auxiliary coefficient extension -/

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


namespace Grey


variable {t u : ℝ} {a a' j j' : ℝ → ℝ}

theorem depth_congr (ht : 0 ≤ t) (h : EqOn a a' (Icc 0 t)) :
    depth a t = depth a' t := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  exact h

theorem along_congr (ht : 0 ≤ t) (p : EqOn a a' (Icc 0 t))
    (q : EqOn j j' (Icc 0 t)) (b : ℝ) : along a j b t = along a' j' b t := by
  have w : EqOn (fun s => Real.exp (depth a s) * j s)
      (fun s => Real.exp (depth a' s) * j' s) (Icc 0 t) := by
    intro s hs
    dsimp only
    rw [depth_congr hs.1 (p.mono (Icc_subset_Icc_right hs.2)),q hs]
  rw [along,along,depth_congr ht p,depth_congr ht w]

/-- Energy along the physical backward ray, evaluated directly in
terms of the measured power representative and electron energy. -/
def localIntensity {W : Set Space} {a : Preparation} {c : ℝ}
    (r : SI.System W) (x : Zone a c 1) (b t : ℝ) (z v : Space) :=
  let f := fun s => Device.emitted r x s (z-(t-s) • v)
  along (fun s => f s / Grey.source x.control b s) f (Grey.source x.control b 0) t

theorem ray_point (t u : ℝ) (z v : Space) :
    z - t • v + u • v = z - (t-u) • v := by
  rw [sub_smul]
  abel

end Grey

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



/-- Each characteristic from the inner tube encounters exactly the
measured squared magnetic field throughout its history. Extending
the field or the initial intensity outside the large tube has no
effect on these values. -/
theorem Record.local_grey (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G) (pχ : 0 < χ)
    (ht : t ∈ Icc (0:ℝ) 10) {z : Space} (hz : z ∈ axisTube (ρ/2) Λ)
    {v : Space} (hv : ‖v‖ ≤ SI.light) :
    (medium x.control pχ env.continuous).intensity (Grey.source x.control χ 0) t z v =
      localIntensity r.system x χ t z v := by
  have eq (s) (hs : s ∈ Icc 0 t) :
      (medium x.control pχ env.continuous).emission s (z - t • v + s • v) =
        emitted r.system x s (z-(t-s) • v) := by
    rw [Grey.emitted x.control pχ env.continuous ⟨hs.1,hs.2.trans ht.2⟩,ray_point,emitted,
      env.agrees r rec.protected_core.undisturbed 0 (by norm_num) _
        (env.cone.ray t ht s hs z hz v hv)]
  unfold Medium.intensity Medium.beam localIntensity
  apply along_congr ht.1 _ (fun {s} hs => eq s hs)
  intro s hs
  dsimp only
  rw [Grey.rate x.control pχ env.continuous ⟨hs.1,hs.2.trans ht.2⟩,← eq s hs,
    Grey.emitted x.control pχ env.continuous ⟨hs.1,hs.2.trans ht.2⟩,Grey.source]

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
