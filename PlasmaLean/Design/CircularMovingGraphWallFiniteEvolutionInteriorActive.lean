/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorTori

/-! # Density change inside the two marked tori for every duration -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

open WallPath WallPath.Nonlinear WallPath.Nonlinear.Evolution
open Evolution.Interior Material

namespace Device

variable {τ b : ℝ} (d : Device τ b) {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {ρ γ : ℝ}

variable {ε : ℝ} {x : Space}

def Active (x : Space) (ρ γ S r floor ε : ℝ) (P : ℝ → Space ≃ₜ Space) :=
  Cell (core d.pair.R d.pair.z) d.v.F P pulsePermeability 512696.52288 ρ γ (Icc 0 S) ∧
  RateBounds P (Icc 0 S) x r ∧ d.Preserved P (Icc 0 S) ∧
  ∀ σ > 0,
    let m := coupled P rest.shell
    Solution d.v d.H d.W pulsePermeability 512696.52288 461426.870592 ρ σ γ m (Icc 0 S) ∧
      ∀ t ∈ Icc 0 S, Evolution.motionEnergy d.v pulsePermeability ρ σ m t ∈ Ico floor ε

/-- A ball of moving labels, with both marked tori fixed. The lifetime
is positive at the stated density. For longer pulses the core density
scales quadratically in the desired duration. -/
theorem active_family (hx : x ∈ core d.pair.R d.pair.z) (pr : 0 < ρ) (pg : 1 < γ)
    (pe : 0 < ε) :
    ∃ T > (0:ℝ), ∃ r > 0, ball x r ⊆ core d.pair.R d.pair.z ∧ ∃ e > 0,
      ∃ P : ℝ → Space ≃ₜ Space, ∀ S > 0,
        d.Active x (ρ/(T/S)^2) γ S r e ε (Evolution.dilate (T/S) P) := by
  have gas : MHD.Gas pulsePermeability 512696.52288 ρ γ :=
    ⟨pulsePermeability_pos,by norm_num,pr,pg⟩
  obtain ⟨s,ps,P,h,_,_,v,g,c⟩ :=
    local_motion gas (inner_side d.v) d.pair_open d.inside_pair hx pe
  have k := kinetic_continuous h.regular d.v.dom.ci pulsePermeability ρ
  have lim : ∀ᶠ t in 𝓝 (0:ℝ), kinetic (core d.v.R d.v.z) P pulsePermeability ρ t < ε :=
    (k.tendsto 0).eventually (gt_mem_nhds c)
  obtain ⟨T,hT,r,hr,b,z,u⟩ := rate_bounds_with h.regular h.launch d.pair_open hx ps v g lim
  refine ⟨T,hT.1,r,hr,b,_,z.floor_pos hr gas.vacuum pr,P,?_⟩
  intro S pS
  have a := div_pos hT.1 pS
  have m := mapsTo_duration hT.1 pS
  have y := h.dilate a.ne' (I' := Icc 0 S) (fun _ ht => Icc_subset_Icc_right hT.2 (m ht))
  refine ⟨y,z.dilate a.ne' m,d.preserve y,?_⟩
  intro σ pσ
  refine ⟨core_solution d.wall (y.enlarge d.inside_pair) (uniqueDiffOn_Icc pS)
    (div_pos pr (sq_pos_of_ne_zero a.ne')) pσ pg,?_⟩
  intro t ht
  rw [resting_energy,kinetic_dilate a.ne']
  exact ⟨z.floor_le h.regular d.v.dom.ci (b.trans d.inside_pair) gas.vacuum.le pr.le (m ht),
    u _ (m ht)⟩

end Device
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
