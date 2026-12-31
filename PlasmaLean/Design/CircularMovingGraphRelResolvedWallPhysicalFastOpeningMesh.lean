/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastOpeningFields

/-! # Spin approximation before trace extraction -/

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


/-- One short interval and one linear error modulus work for every
scattering vector. The refinement threshold can depend on time. -/
theorem opening_mesh (d : Loaded b W S w Λ) (q : b.Q ≤ L)
    (hi : Rel.Collision.A + 7000 ≤ F) :
    ∃ T ∈ Ioc (0:ℝ) 1, ∃ C > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∀ r : d.Evolution L hi α, ∀ t ∈ Ioc 0 T, ∀ᶠ n in atTop,
        Bound (⇑((r.run n).f t) -
          spin x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) α t) (t*C) := by
  obtain ⟨B,h⟩ := opening_fields d q hi
  obtain ⟨K,k,g⟩ := Angular.cost (q:=charges (Spatial.chargeUnit ε)) (T:=10)
    (ρ:=b.P.loss+shift b.P) (M:=b.P.A) (N:=b.N) (P:=b.Q)
    (Lift.physical L (Sensors.radial _ b.box F hi) v.a.p b.P)
  obtain ⟨V,pv,l⟩ := spin_advect d.profile.data B
  let T := min 1 (1 / (4*K+1))
  have ht : T ∈ Ioc (0:ℝ) 1 := ⟨lt_min one_pos (by positivity),min_le_left ..⟩
  refine ⟨T,ht,3+4*initialCost x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) K V,
    by unfold initialCost; have := size_nonneg (envelope x (Spatial.chargeUnit ε)
      (J.state w Λ (S (w/Λ)))); positivity,?_⟩
  intro α p r t u
  have a : t ≤ 1 := u.2.trans ht.2
  have m : 4*t*K ≤ 1 := by
    have q := (le_div_iff₀ (by positivity : 0 < 4*K+1)).mp (u.2.trans (min_le_right ..))
    nlinarith [u.1]
  have o := early d.profile.data p (R:=Λ*b.R) (p:=by norm_num) g k l pv
    (show t ∈ Ioc (0:ℝ) 10 from ⟨u.1,a.trans (by norm_num)⟩) a m
  have lim : Tendsto r.ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨r.thin,Eventually.of_forall r.pos⟩
  filter_upwards [h α p r,lim.eventually o] with n i z
  exact z (r.run n).full d.profile.data.law
    (fun u ht => i.1 u (Icc_subset_Icc_right a ht))
    (fun u ht => i.2 u (Icc_subset_Icc_right a ht))

end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
