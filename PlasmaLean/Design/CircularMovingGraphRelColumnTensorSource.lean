/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnTensorLimit
public import PlasmaLean.Design.CircularMovingGraphRelColumnKineticTested

/-! # Product test identities for the physical collision source and launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species Average
open Kernel.Local.Reaction Planar Pulse.Sample
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

variable {S A C L : ℝ} {τ : ℕ → ℝ} {a : ℕ → Space} {z : ℕ → ℕ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {g : Fin 6 → Spacetime → Space → ℝ}
    {fₙ : ℕ → ℝ → Total} {s : Rel.Transfer.Sensors} {P : Parameters}
    {ψ : ℝ × Space → ℝ} {f : Species.Momentum → ℝ}

theorem tensor_initial (x₀ : Total) (hf : Kinetic.Probe f) (c : Continuous ψ)
    (k : HasCompactSupport ψ) :
    let I := fun x => integralTest f (atPoint x₀ x) * ψ (0,x)
    Integrable I ∧ Pulse.moment (tensor ψ f) 0 x₀ = ∫ x, I x := by
  intro I
  have j := tensor_test hf c k
  obtain ⟨D,bd⟩ := j.bound
  let G := fun y : Species.Phase => x₀ y * Pulse.eval (tensor ψ f) 0 y
  have g : Integrable G Species.ν :=
    (L1.integrable_coeFn x₀).mul_bdd (j.eval_cont 0).aestronglyMeasurable
      (ae_of_all _ fun y => by simpa only [Complex.norm_real] using bd 0 y)
  have u : (fun x => ∫ y, G (x,y) ∂Species.μ) =ᵐ[volume] I := by
    filter_upwards [RelFiber.curry_ae ENNReal.one_ne_top x₀] with x hx
    unfold I integralTest
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [hx] with y hy
    change atPoint x₀ x y = x₀ (x,y) at hy
    change x₀ (x,y) * (ψ (0,x) * f y) = atPoint x₀ x y * f y * ψ (0,x)
    rw [hy]
    ring
  exact ⟨g.integral_prod_left.congr u,(integral_prod _ g).trans (integral_congr_ae u)⟩

/-- The full source is paired at fixed momentum before integrating in lab
space and time. The launch and support cap can be arbitrary. -/
theorem tensor_source (w : Pulse.Sample τ fₙ S L C a s P F z g) (d : Calibrated)
    (ha : A ∈ Ioo 0 S) (fast : s.w.χ = Rel.Transfer.Window.alphaGate)
    (plateau : ∀ y ∈ closedBall (0:Space) L, s.v.χ y = 1)
    (hf : Kinetic.Probe f) (c : Continuous ψ) (k : HasCompactSupport ψ) :
    let J := fun x : ℝ × Space =>
      Kinetic.sourceMoment d P f (cellsOf L g (WithLp.toLp 2 x)) * ψ x
    Integrable J (strip A) ∧
      (∫ t in (0:ℝ)..A, lawMoment s d P L g (tensor ψ f) t) = ∫ x, J x ∂strip A := by
  intro J
  let φ := tensor ψ f
  have h := tensor_test hf c k
  obtain ⟨_,m,q⟩ := region_bounds h A
  have : IsFiniteMeasure (volume.restrict (region A φ)) := ⟨by simpa using m⟩
  let G := paired s d P L g φ
  have i : IntegrableOn G (region A φ) :=
    (((w.shorten ha.2.le).regional.subset q).law d (laboratory h _)).limit
  have j := (region_strip h G i (by
    intro t ht x hx
    simp [G,paired,φ,region_off ht hx])).1
  have st := stopped_strip ha.2.le (w.regional.cells.mono fun _ e => e.limit)
  have eq : (fun y : ℝ × Space => G (WithLp.toLp 2 y)) =ᵐ[strip A] J := by
    filter_upwards [st] with y hy
    have r := s.raw_eq d P hy.box hy.fuel fast (by
      filter_upwards [hy.support] with x hx
      by_cases b : x.2 ∈ closedBall (0:Space) L
      · rw [plateau _ b,one_mul]
      rw [hx b,mul_zero])
    unfold G paired J Kinetic.sourceMoment
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [r] with x ex
    rw [ex]
    change _ * (ψ y * f x) = _
    ring
  refine ⟨j.congr eq,?_⟩
  rw [← integral_congr_ae eq,intervalIntegral.integral_of_le ha.1.le]
  exact (integral_prod _ j).symm

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
