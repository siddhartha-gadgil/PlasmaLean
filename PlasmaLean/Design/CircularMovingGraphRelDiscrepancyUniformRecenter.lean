/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyUniformCone

/-! # Spatial localization on a single recentered species -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
open Fields MeasureTheory Set Filter Topology Metric Planar Column Sheet Discrepancy.Comparison Lateral
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

open Sample Spatial
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    {φ χ : Weight}

open Rel.Kernel.Local.Reaction

def single (i : Fin 6) (w : Space → ℝ) (j : Fin 6) (p : Space) := place i w (j,p)

theorem single_eval {i : Fin 6} {w : Space → ℝ} {a y : Space}
    {u : Total} {t : ℝ} {F : Fin 6 → Spacetime → Space → ℝ}
    (h : ∀ᵐ p : Space, u (y+a,i,p) = F i (stamp (y,t)) p) :
    (∫ z, |u (y+a,z) - eval (offsetTest a χ) t (y+a,z)| * mass (single i w) z ∂Species.μ) =
    ∫ p, |F i (stamp (y,t)) p - χ i (t,y,p)| * w p := by
  rw [← place_integral i (fun p => |F i (stamp (y,t)) p - χ i (t,y,p)| * w p)]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae h] with z hp
  obtain ⟨j,p⟩ := z
  dsimp only at hp
  by_cases e : j = i
  · subst j
    simp [mass,single,place,hp,eval,offsetTest]
  simp [mass,single,place,e]

def translated (a : Space) : Coordinates :=
  ⟨LinearIsometryEquiv.refl ℝ Space,a,fun _ _ => rfl⟩

def back (a : Space) (z : Base) : Base := (z.1+a,z.2)

theorem recenter {v C : ℝ} {x a : Space} {U J : Base → ℝ} {F : Base → Space}
    (d : Inputs (x+a) T v U F 0 J)
    (b : ∀ᵐ z ∂cylinder (x+a) T, |J z| ≤ C) :
    Inputs x T v (U ∘ back a) (F ∘ back a) 0 (J ∘ back a) ∧
      ∀ᵐ z ∂cylinder x T, |(J ∘ back a) z| ≤ C := by
  have eq : Rotate.position (translated a) (x+a) = x := by
    change x+a-a=x
    simp
  have l := turn_law (translated a) d
  have k := (turn_cyl (translated a) (x+a) T).symm.quasiMeasurePreserving.ae b
  rw [eq] at l k
  exact ⟨l,k⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
