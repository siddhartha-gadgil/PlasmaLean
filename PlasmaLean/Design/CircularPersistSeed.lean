/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRigidArcs
public import PlasmaLean.Design.CircularPersistBack

/-! # Canonical return on the seed launch domain -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract
open scoped RealInnerProductSpace

variable {p : Poly}

theorem seed_path (F : Flow p (2*π)) {z : Plane} (hz : z ∈ F.LaunchDomain) :
    Path (target p) (2*π) z (F.u z) := by
  have h := interior_subset hz
  refine ⟨h.1,?_⟩
  intro t ht
  obtain ⟨d,a⟩ := h.2 t ht
  exact ⟨d,a.contDiffAt⟩

theorem seed_back (F : Flow p (2*π)) {z : Plane} (hz : z ∈ F.LaunchDomain) :
    back (target p) (2*π) =ᶠ[𝓝 z] F.returnMap := by
  have op : IsOpen F.LaunchDomain := isOpen_interior
  filter_upwards [op.mem_nhds hz] with y hy
  exact (seed_path F hy).back_eq two_pi_pos.le

end PlasmaLean.Circular.Construction.Flow.Persist
