/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyPlaneMaxwellAmpere

/-! # Lifting the complete Maxwell system to compact spatial regions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Plane
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Column Column.Change Column.Sheet Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open Average (Spacetime)
open Cone (Tangent)
open scoped RealInnerProductSpace ContDiff ENNReal

variable (c : Coordinates) {T : ℝ} {D : Set Space} {φ : ℝ × Space → ℝ}
variable {X Y J : ℝ × ℝ → Space} {ρ : ℝ × ℝ → ℝ} {A : ℝ → Space}

theorem div_tested (z : Divergence T X ρ) :
    Tested T (fun y => (0,X y)) ρ 0 0 := by
  intro ψ a b h k y
  refine (z _ _ _ h k y).replace ?_ ?_
  · intro x
    simp [bill]
  · intro x
    simp

theorem div_response (X : ℝ × ℝ → Space) (ρ : ℝ × ℝ → ℝ)
    (φ : ℝ × Space → ℝ) (y : ℝ × Space) :
    gauss (lift c X) (scalar c ρ) φ (WithLp.toLp 2 y) =
      full c φ (fun z => (0,X z)) ρ y := rfl

theorem gauss_lift (p : 0 ≤ T) (k : IsCompact D)
    (u : Regular T X) (v : Regular T ρ) (z : Divergence T X ρ) :
    Gauss T D (lift c X) (scalar c ρ) := by
  intro φ h
  have l : Line.Bounded (0 : ℝ → ℝ) := ⟨measurable_const,0,by simp⟩
  have m := transfer c p k h ((Regular.constant T (0:ℝ)).prod u) v l l (div_tested z)
  rw [section_formula k.measurableSet _ ?_]
  · simp_rw [div_response]
    simpa only [Pi.zero_apply,mul_zero,integral_zero,sub_zero] using m.symm
  intro t ht x hx
  exact off c h (fun y => (0,X y)) ρ ht hx

theorem vector_zero : lift c 0 = 0 := by
  funext x
  exact map_zero c.O.symm

theorem trace_zero : trace c 0 = 0 := by
  funext x
  exact map_zero c.O.symm

theorem vector_neg (X : ℝ × ℝ → Space) : lift c (-X) = -lift c X := by
  funext x
  exact map_neg c.O.symm _

theorem lifted {B : ℝ} (p : 0 ≤ T) (k : IsCompact D)
    (u : Regular T X) (v : Regular T Y) (j : Regular T J)
    (b : Regular T ρ) (i : Line.Incident A B) (law : LineLaws T X Y J ρ A) :
    Laws T D (lift c X) (lift c Y) (lift c J) (scalar c ρ)
      0 (trace c A) (trace c (fun z => X (T,z))) (trace c (fun z => Y (T,z))) := by
  have y : Line.Incident 0 0 := ⟨measurable_const,by simp⟩
  have z : Regular T (0 : ℝ × ℝ → Space) := Regular.constant T _
  have n : Regular T (-X) := u.comp (g := fun x => -x) continuous_id.neg
  refine ⟨?_,?_,gauss_lift c p k u b law.charge,?_⟩
  · have g := evolution c p k u v j y law.ampere
    rwa [trace_zero] at g
  · have g := evolution c p k v n z i law.faraday
    rwa [vector_zero,vector_neg] at g
  exact gauss_lift c p k v (Regular.constant T _) law.magnetic

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Plane
