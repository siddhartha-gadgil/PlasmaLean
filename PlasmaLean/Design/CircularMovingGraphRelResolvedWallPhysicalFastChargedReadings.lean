/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastChargedEnergy

/-! # Strong preservation of reaction power at each positive time -/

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

def NearPower (η : ℝ) (a : Space → Cell) (U : Total) (g : Cell → ℝ) :=
  let q := fun z => g (a z) - g (atPoint U z)
  MemLp q 2 volume ∧ (∫ z, q z ^ 2) ≤ η ^ 2

def PowerLimit (d : Loaded b W S w Λ) (L : ℝ) {F : ℝ}
    (hi : Rel.Collision.A+7000 ≤ F) (Y : ℝ → RelJump.Square) (s η : ℝ) (g : Cell → ℝ) :=
  ∃ H > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H ≤ α i) →
    ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc s (10:ℝ),
      ∀ U : Total, ⇑U =ᵐ[Species.ν] ⇑(Y t) → NearPower η (r.cells t) U g

theorem Controlled.read (c : Controlled d L hi) (h : Chamber d L hi)
    (f : L ≤ F) (y : Isotropic d L hi Y)
    {g : Species.Momentum → ℝ} {a : Cell → ℝ} (l : Continuous g)
    (i : ∀ {U}, Packed b.P (b.P.A+10*b.N) L U → powerTest v.a.p b.P g U = a U)
    (p : s ∈ Ioo (0:ℝ) 10) (e : 0 < η) :
    PowerLimit d L hi Y s η a := by
  obtain ⟨H,j,u⟩ := c.moment h f y l p e
  obtain ⟨σ⟩ := b.source F hi
  refine ⟨H,j,?_⟩
  intro α n k K r t ht U w
  have tp : t ∈ Ioc (0:ℝ) 10 := ⟨p.1.trans_le ht.1,ht.2⟩
  obtain ⟨V,z,m⟩ := h.total y tp
  have j : V = U := Lp.ext (z.trans w.symm)
  subst V
  have b₀ : (fun z => powerTest v.a.p b.P g (r.cells t z) -
      powerTest v.a.p b.P g (atPoint U z)) =ᵐ[volume]
      fun z => a (r.cells t z) - a (atPoint U z) := by
    filter_upwards [h.eligible y (Ioc_subset_Icc_self tp) w m] with z j
    have a₀ : Packed b.P (b.P.A+10*b.N) L (r.cells t z) :=
      ⟨b.box,r.traces.box _ _,r.traces.fuel _ _,r.traces.support _ _⟩
    have a₁ : Packed b.P (b.P.A+10*b.N) L (atPoint U z) :=
      ⟨b.box,j.1.mono (add_le_add_right (mul_le_mul_of_nonneg_right tp.2 σ.safe.growth) _),
        j.2.1,j.2.2⟩
    rw [i a₀,i a₁]
  obtain ⟨k₀,o⟩ := u α n k r t ht U w
  exact ⟨k₀.ae_eq b₀,(integral_congr_ae (b₀.symm.pow_const 2)).trans_le o⟩

/-- One charged-rate threshold for all three two-body kinetic powers:
consumed fuel, fast helium born and neutrons born. These powers are
in normalized units before conversion to watts per cubic metre. -/
theorem Controlled.powers (c : Controlled d L hi) (h : Chamber d L hi)
    (f : L ≤ F) (y : Isotropic d L hi Y)
    (p : s ∈ Ioo (0:ℝ) 10) (e : 0 < η) :
    ∃ H > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc s (10:ℝ),
      ∀ U : Total, ⇑U =ᵐ[Species.ν] ⇑(Y t) →
        NearPower η (r.cells t) U (Operation.lossK v.a.p b.P) ∧
        NearPower η (r.cells t) U (Operation.produced v.a.p b.P) ∧
        NearPower η (r.cells t) U (fun X => Rel.Q * Operation.events v.a.p b.P X +
          Operation.lossK v.a.p b.P X - Operation.produced v.a.p b.P X) := by
  obtain ⟨B,n,b₁⟩ := c.read h f y fuel_cont (fun {_} h => consumed h) p e
  obtain ⟨C,_,b₂⟩ := c.read h f y (energy_cont 4) (fun {_} h => produced h) p e
  obtain ⟨D,_,b₃⟩ := c.read h f y (energy_cont 5) (a:=fun X => Rel.Q * Operation.events v.a.p b.P X +
    Operation.lossK v.a.p b.P X - Operation.produced v.a.p b.P X) (fun {_} h => neutron h) p e
  refine ⟨max B (max C D),lt_max_of_lt_left n,?_⟩
  intro α j k K r t u U z
  exact ⟨b₁ α j (fun i l => (max_le_iff.mp (k i l)).1) r t u U z,
    b₂ α j (fun i l => (max_le_iff.mp (max_le_iff.mp (k i l)).2).1) r t u U z,
    b₃ α j (fun i l => (max_le_iff.mp (max_le_iff.mp (k i l)).2).2) r t u U z⟩

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
