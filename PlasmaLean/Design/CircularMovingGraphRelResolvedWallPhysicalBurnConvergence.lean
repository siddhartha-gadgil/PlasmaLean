/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalBurnCeiling
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalBurnLayer

/-! # Convergence of local fusion yields on all cuts and all prefixes -/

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
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast
open Stability (AtTime CellsClose homogeneous slabMeasure homogeneous_lp)
variable {Y : ℝ → RelJump.Square} {D : Set Space} {t B : ℝ}
    {Z : Pulse.Exterior.Profile} {V : ℝ → Cell}
variable {A R n : ℝ} {z : Zone v.a c n} {s : ℝ} {U : Set Space}

/-- A single high-rate threshold works for every measurable cut in D
and every prefix of the ten-second run, including the initial layer.
A priori there is no pointwise or uniform-in-position phase estimate. -/
theorem Controlled.burn (g : Controlled d L hi) (y : Isotropic d L hi Y)
    (cfg : Settings (gate b hi) b.P A R L c) (cov : (inventory z).Cover A R)
    (fd : volume D ≠ ⊤)
    (a : ∀ t ∈ Icc (0 : ℝ) 10, ∀ᵐ u ∂Species.ν,
      u.1 ∈ D → Y t u = value (inventory z).profile t u.2) (e : 0 < η) :
    ∀ᶠ α : Fin 6 → ℝ in atTop, ∀ {K} (r : Physical d L hi α K),
      ∀ U ⊆ D, MeasurableSet U → ∀ t ∈ Icc (0 : ℝ) 10,
        |Stability.burn v.a.p b.P r.cells U t - volume.real U * (n * z.s.burn t)| < η := by
  have pc : 0 ≤ yieldPrice b hi L D := Real.sqrt_nonneg _
  have q : 0 ≤ b.P.rate := by
    have w := Stability.reference cfg cov (by norm_num : (0:ℝ) ∈ Icc 0 10)
    have j : Packed b.P (b.P.A+10*b.N) L ((inventory z).cell 0) :=
      ⟨b.box,radial_box cfg cov 0 (by norm_num),w.fuel,w.support⟩
    have o := Operation.event_bound v.a.p j
    exact o.1.trans o.2
  obtain ⟨s,h,δ,p,k⟩ := initial_layer
    (mul_nonneg (measureReal_nonneg (μ:=volume) (s:=D)) q) pc e
  filter_upwards [g.strong y h p] with α j K r U sub mu t ht
  let f := (Rel.Kernel.rates z.fit v.a.ht z.d).rate
  let l (t : ℝ) := volume.real U * (n * f t)
  let u := Stability.count v.a.p b.P r.cells U
  have i : IntervalIntegrable u volume 0 10 :=
    (Stability.count_int r.packed_cells (ne_top_of_le_ne_top fd (measure_mono sub))
      (by norm_num : (10:ℝ) ∈ Icc 0 10)).1
  have w : IntervalIntegrable f volume 0 10 :=
    ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
      (Rel.Kernel.rates z.fit v.a.ht z.d).cR
  have v : IntervalIntegrable l volume 0 10 := (w.const_mul _).const_mul _
  have w₀ : uIcc (0 : ℝ) t ⊆ uIcc (0 : ℝ) 10 := by
    rw [uIcc_of_le ht.1,uIcc_of_le (by norm_num : (0:ℝ) ≤ 10)]
    exact Icc_subset_Icc_right ht.2
  have m : (∫ a in (0 : ℝ)..t, l a) = volume.real U * (n * z.s.burn t) := by
    unfold l f
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,z.s.events ht]
  rw [Stability.burn,← m,← intervalIntegral.integral_sub (i.mono_set w₀) (v.mono_set w₀)]
  refine k (fun u' => u u' - l u') (i.sub v)
    (fun _ ht => rate_coarse r cfg cov fd ht sub) ?_ t ht
  intro t h'
  have ht' : t ∈ Icc (0 : ℝ) 10 := ⟨h.1.le.trans h'.1,h'.2⟩
  obtain ⟨f,b',e'⟩ := j r t h'
  exact rate_error r cfg cov fd ht' (a t ht') b' e' mu sub

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
