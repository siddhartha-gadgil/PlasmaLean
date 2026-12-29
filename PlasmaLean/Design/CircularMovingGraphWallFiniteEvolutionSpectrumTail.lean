/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionSpectrumCrossing

/-! # A uniform tail bound suffices at the exit radius -/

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

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths}

namespace Spectrum

variable {f g : Label} {ε δ : ℝ} {S : Finset FaceMode}

variable {B : ℝ}

/-- One finite cutoff and one bound on its complementary tail suffice.
No Fourier moment above order seven appears in the conditions. -/
theorem LowModes.no_exit (e : LowModes v H W μ p q i o Ψ δ B)
    (pe : ε ∈ Ioc (0:ℝ) δ) (S : Finset FaceMode) {r : ℝ} (pr : 0 < r)
    {T : ℝ} (pt : 0 < T) (sol : Solution v H W μ p q ρ σ γ m (Icc 0 T))
    (small : B * price S * motionEnergy v μ ρ σ m 0 < r^2)
    (f g : ℝ → Label) (c : ContinuousOn (fun t => radius (f t) (g t)) (Icc 0 T))
    (start : radius (f 0) (g 0) < ε)
    (data : ∀ t ∈ Icc (0:ℝ) T, radius (f t) (g t) = ε →
      FiniteLift.Regular (f t) ∧ FiniteLift.Regular (g t) ∧
      Graphs i o Ψ W (f t) (g t) (m.gap t) ∧ outside S (f t) + outside S (g t) ≤ ε-r) :
    ∀ t ∈ Icc (0:ℝ) T, radius (f t) (g t) < ε := by
  intro t ht
  by_contra! hit
  have sub : Icc (0:ℝ) t ⊆ Icc (0:ℝ) T := Icc_subset_Icc_right ht.2
  obtain ⟨x,hx,w⟩ := intermediate_value_Icc ht.1 (c.mono sub)
    (show ε ∈ Icc (radius (f 0) (g 0)) (radius (f t) (g t)) from ⟨start.le,hit⟩)
  change radius (f x) (g x) = ε at w
  obtain ⟨cf,cg,l,b⟩ := data x (sub hx) w
  exact b.not_gt (e.crossing pe S pr sol isCompact_Icc (convex_Icc 0 T) (uniqueDiffOn_Icc pt)
    (left_mem_Icc.mpr pt.le) (sub hx) small cf cg w l)

def Tight (P : Label → Label → Prop) :=
  ∀ r > (0:ℝ), ∃ S : Finset FaceMode, ∀ f g,
    FiniteLift.Regular f → FiniteLift.Regular g → P f g → outside S f + outside S g ≤ r

def Protected (v : TraceVacuum l j A M G F) (H : Space → Space) (W : Set Space)
    (μ p q : ℝ) (i o : CurvedFace) (Ψ : Space ≃ₜ Space) (ε : ℝ)
    (P : Label → Label → Prop) :=
  ∃ a > (0:ℝ), ∀ {T ρ σ γ : ℝ} {m : Paths}, 0 < T →
    Solution v H W μ p q ρ σ γ m (Icc 0 T) → motionEnergy v μ ρ σ m 0 < a →
    ∀ f g : ℝ → Label, ContinuousOn (fun t => radius (f t) (g t)) (Icc 0 T) →
    radius (f 0) (g 0) < ε →
    (∀ t ∈ Icc (0:ℝ) T, radius (f t) (g t) = ε →
      FiniteLift.Regular (f t) ∧ FiniteLift.Regular (g t) ∧
      Graphs i o Ψ W (f t) (g t) (m.gap t) ∧ P (f t) (g t)) →
    ∀ t ∈ Icc (0:ℝ) T, radius (f t) (g t) < ε

theorem LowModes.tight (e : LowModes v H W μ p q i o Ψ δ B) (pb : 0 ≤ B)
    (pe : ε ∈ Ioc (0:ℝ) δ) {P : Label → Label → Prop} (hw : Tight P) :
    Protected v H W μ p q i o Ψ ε P := by
  obtain ⟨S,w⟩ := hw (ε/2) (half_pos pe.1)
  obtain ⟨a,pa,limit⟩ := exists_pos_mul_lt (pow_pos (half_pos pe.1) 2) (B * price S)
  refine ⟨a,pa,?_⟩
  intro T ρ σ γ m pt sol l f g c start data
  apply e.no_exit pe S (half_pos pe.1) pt sol
    ((mul_le_mul_of_nonneg_left l.le (mul_nonneg pb (nonneg S))).trans_lt limit) f g c start
  intro t ht hit
  obtain ⟨cf,cg,k,d⟩ := data t ht hit
  exact ⟨cf,cg,k,(w _ _ cf cg d).trans_eq (by ring)⟩

end Spectrum

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
