/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallOuterShellEndpoints

/-! # Compactness for pointwise bounded face tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

theorem limit_test {α : Type} (l : Ultrafilter α) (T : α → FaceTest)
    (bd : ∀ φ, Continuous φ → ∃ C : ℝ, ∀ n, ‖T n φ‖ ≤ C) :
    ∃ U : FaceTest, ∀ φ, Continuous φ → Tendsto (fun n => T n φ) l.toFilter (𝓝 (U φ)) := by
  let P : Submodule ℂ (Plane → ℂ) :=
    { carrier := {f | Continuous f}
      zero_mem' := continuous_const
      add_mem' := fun h k => Continuous.add h k
      smul_mem' := fun s _ h => Continuous.const_smul h s }
  have lim (f : P) : ∃ z : ℂ, Tendsto (fun n => T n f.val) l.toFilter (𝓝 z) := by
    obtain ⟨C,hC⟩ := bd f.val f.property
    let g := fun n => T n f.val
    have mem : closedBall (0:ℂ) C ∈ l.map g := by
      change ∀ᶠ n in l.toFilter, g n ∈ closedBall (0:ℂ) C
      exact Eventually.of_forall fun n => by simpa [mem_closedBall,g] using hC n
    obtain ⟨z,_,hz⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' (l.map g) mem
    exact ⟨z,hz⟩
  choose u hu using lim
  let L : P →ₗ[ℂ] ℂ :=
    { toFun := u
      map_add' := by
        intro f g
        apply tendsto_nhds_unique (hu (f+g))
        simpa only [Submodule.coe_add,map_add] using (hu f).add (hu g)
      map_smul' := by
        intro s f
        apply tendsto_nhds_unique (hu (s • f))
        simpa only [Submodule.coe_smul_of_tower,map_smul,RingHom.id_apply] using
          (hu f).const_smul s }
  obtain ⟨U,e⟩ := L.exists_extend
  refine ⟨U,?_⟩
  intro φ h
  have eq : U φ = u ⟨φ,h⟩ := DFunLike.congr_fun e (⟨φ,h⟩ : P)
  rw [eq]
  exact hu _

end Persist

end PlasmaLean.Circular.Construction.Flow
