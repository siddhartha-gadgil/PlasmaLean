/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothSpatial
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Analysis.Convex.TotallyBounded
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-! # Spatial regularization of Maxwell feedback -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate ContDiff

def RealCurrent (J : Current) := ∀ᵐ x, bar (J x) = J x

namespace Kernel
variable (k : Kernel)

theorem source_real {J : Current} (r : RealCurrent J) : RealState (k.source J) := by
  rw [real_iff,source,← conjugate.integral_comp_comm (k.shift_integrable J)]
  apply integral_congr_ae
  filter_upwards [r] with y h
  apply Lp.ext
  filter_upwards [bar.coeFn_compLp (k.shift y (J y)),k.shift_ae y (J y)] with x a b
  change bar.compLp (k.shift y (J y)) x = k.shift y (J y) x
  rw [a,b,map_smul,h]

theorem observe_real {u : State} (r : RealState u) (y : Space) :
    bar (k.observe u y) = k.observe u y := by
  rw [observe,← bar.integral_comp_comm (k.observe_int u y)]
  apply integral_congr_ae
  have e : ∀ᵐ x, conjugate u x = bar (u x) := bar.coeFn_compLp u
  rw [(real_iff _).mp r] at e
  filter_upwards [e] with x h
  rw [map_smul,← h]

theorem coupled_real {S : ℝ} (p : 0 ≤ S) {u : State} (real : RealState u) (J : Currents S)
    (x : History S) (e : ∀ t : Window S, x t = forced u (extend p (k.drive J)) t.val)
    (r : ∀ t, RealCurrent (J t)) (t : Window S) : RealState (x t) := by
  rw [e t]
  apply forced_real real ((extend_cont p (k.drive J)).intervalIntegrable 0 t.val)
  filter_upwards with y
  change RealState (-k.source (J (projIcc 0 S p y)))
  rw [real_iff,map_neg,(real_iff _).mp (k.source_real (r _))]

end Kernel

variable {S : ℝ}

def realHistory (S : ℝ) := {x : History S | ∀ t, RealState (x t)}

def project : State →L[ℝ] State := (2:ℝ)⁻¹ • (1 + conjugate)

def realPart (x : History S) : History S := ContinuousMap.comp ⟨project,project.continuous⟩ x

theorem realPart_mem (x : History S) : realPart x ∈ realHistory S := by
  intro t
  have e : ∀ᵐ y, conjugate (x t) y = bar (x t y) := bar.coeFn_compLp _
  change RealState ((2:ℝ)⁻¹ • (x t + conjugate (x t)))
  filter_upwards [e,Lp.coeFn_add (x t) (conjugate (x t)),
    Lp.coeFn_smul (2:ℝ)⁻¹ (x t + conjugate (x t))] with y h i j n
  rw [j,Pi.smul_apply,i,Pi.add_apply,h]
  simp [bar_apply,Complex.real_smul]

theorem realPart_fix {x : History S} (h : x ∈ realHistory S) : realPart x = x := by
  ext t : 1
  change (2:ℝ)⁻¹ • (x t + conjugate (x t)) = x t
  rw [(real_iff _).mp (h t),← two_smul ℝ,inv_smul_smul₀ (by norm_num)]

namespace Kernel
variable (k : Kernel)

structure Solution (p : 0 ≤ S) (u : State) (A : History S → Currents S)
    (x : History S) : Prop where
  real : x ∈ realHistory S
  equation : ∀ t : Window S, x t = forced u (extend p (k.drive (A x))) t.val
  balance : ∀ t : Window S, ‖x t‖^2 - ‖u‖^2 = -(∫ s in (0:ℝ)..t.val, 2 * (∫ y,
      inner ℂ (k.observePath x (projIcc 0 S p s) y) (A x (projIcc 0 S p s) y)).re)
  constraints : ∀ ρ : ℝ → ScalarTest → ℂ,
    (∀ φ ψ : ScalarTest, ∀ h : HasCompactSupport (⇑φ), HasCompactSupport (⇑ψ) →
      divergence u φ ψ = ρ 0 (k.mollify φ h)) →
    (∀ (t : Window S) (φ ψ : ScalarTest), HasCompactSupport (⇑φ) →
      HasCompactSupport (⇑ψ) → ρ t.val φ = ρ 0 φ +
        ∫ s in (0:ℝ)..t.val, ∫ y, inner ℂ (gradients φ ψ y) (A x (projIcc 0 S p s) y)) →
    ∀ (t : Window S) (φ ψ : ScalarTest) (h : HasCompactSupport (⇑φ)),
      HasCompactSupport (⇑ψ) → divergence (x t) φ ψ = ρ t.val (k.mollify φ h)

/-- Only real prescribed histories need to be solved. The supplied solver may include
any fixed background field in its evaluation of the force. -/
theorem solve (p : 0 ≤ S) {u : State} (r : RealState u) (A : History S → Currents S)
    (ca : ∀ t : Window S, ∀ x ∈ realHistory S, ∀ y ∈ realHistory S,
      (∀ s : Window S, s.val ≤ t.val → x s = y s) → A x t = A y t)
    (c : ContinuousOn A (realHistory S)) {K : Set Space} (cp : IsCompact K)
    {M : ℝ} (m : 0 < M) (ran : ∀ x ∈ realHistory S, ∀ t, RealCurrent (A x t) ∧
      ‖A x t‖ ≤ M ∧ ∀ᵐ y, y ∉ K → A x t y = 0) :
    ∃ x : History S, k.Solution p u A x := by
  let F := k.drive ∘ A ∘ realPart
  have fc : Causal F := by
    intro t x y e
    have j := ca t _ (realPart_mem x) _ (realPart_mem y)
      (fun s hs => congrArg project (e s hs))
    exact congrArg (fun z => -k.source z) j
  have ct : Continuous F :=
    (ContinuousMap.continuous_postcomp ⟨_,k.source_cont.neg⟩).comp
      (c.comp_continuous (ContinuousMap.continuous_postcomp ⟨project,project.continuous⟩)
        realPart_mem)
  obtain ⟨T,b,h⟩ := k.source_compact cp m
  obtain ⟨x,e⟩ := feedback p u fc ct (b.image continuous_neg) (fun y t =>
    ⟨_,h _ (ran _ (realPart_mem y) t).2.1 (ran _ (realPart_mem y) t).2.2,rfl⟩)
  have hx : x ∈ realHistory S :=
    k.coupled_real p r (A (realPart x)) x e (fun t => (ran _ (realPart_mem x) t).1)
  change ∀ t : Window S, x t = forced u (extend p (k.drive (A (realPart x)))) t.val at e
  rw [realPart_fix hx] at e
  exact ⟨x,hx,e,k.coupled_work p u _ x e,k.coupled_gauss p u _ x e⟩

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
