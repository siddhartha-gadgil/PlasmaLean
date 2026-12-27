/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnSheetReactionOutlet

/-! # Orthogonal covariance of physical cell reactions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Sheet
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Rel.Kernel Kernel.Local Kernel.Local.Reaction Rel.Transfer Flight Flight.Species
open scoped ENNReal
open scoped RealInnerProductSpace ContDiff

variable (R : Space ≃ₗᵢ[ℝ] Space) {P : Parameters} {u : Cell} {C L : ℝ}

theorem invariant_integral (u : Cell) (i : Fin 6) {F : Space → ℝ → ℝ}
    (a : ∀ x v, F (R x) v = F x v) :
    (∫ x, F x (rotate R u (i,x))) = ∫ x, F x (u (i,x)) := by
  refine Eq.trans ?_ (R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding _)
  apply integral_congr_ae
  filter_upwards [rotate_slot R u i] with x hx
  simp only [hx,a]

theorem counts (u : Cell) (i : Fin 6) : rawCount (rotate R u) i = rawCount u i :=
  invariant_integral R u i (F:=fun _ v => v) (fun _ _ => rfl)

theorem mean (u : Cell) : rawMean (rotate R u) = rawMean u := by
  unfold rawMean
  rw [counts]
  congr 1
  apply invariant_integral (F:=fun x v => v * shellK (restEnergy Bosch.electron) x)
  simp [shellK]

theorem gate (d : Calibrated) (u : Cell) : rawGate d (rotate R u) = rawGate d u := by
  simp only [rawGate,mean,counts]

theorem fast (u : Cell) : rawFast (rotate R u) = rawFast u := by
  apply invariant_integral (F:=fun x v => Window.alphaGate x * v)
  simp [Window.alphaGate,shellK]

theorem deposit (u : Cell) : rawDeposit (rotate R u) = rawDeposit u := by
  have j := invariant_integral R u 4 (F:=fun x v => Window.alphaGate x * v * shellK Collision.A x)
    (by simp [Window.alphaGate,shellK])
  rw [rawDeposit,rawDeposit,fast,j]

theorem kinetic (m : ℝ) (x : Space) :
    pressureTest m (R x) = pressureTest m x := by
  simp only [pressureTest,kineticTest,labH_rotate]

theorem pressure (d : Calibrated) (P : Parameters) (u : Cell) :
    rawPressure d P (rotate R u) = rawPressure d P u := by
  have a : rawScore P lostU (rotate R u) = rawScore P lostU u := by
    apply score_covariant
    simp [lostU,rotatePair,kinetic]
  have b : rawScore P bornU (rotate R u) = rawScore P bornU u := by
    apply score_covariant
    intro z
    unfold bornU
    rw [cov_observe R (cov_alpha R)]
    simp only [Function.comp_def,kinetic]
  have j := invariant_integral R u 4
    (F:=fun x v => Window.alphaGate x * v * pressureTest Collision.A x)
    (by simp [Window.alphaGate,shellK,kinetic])
  rw [rawPressure,rawPressure,fast,a,b,j]

theorem removed (d : Calibrated) (P : Parameters) (u : Cell) :
    rawRemoved d P (rotate R u) = rawRemoved d P u := by
  simp only [rawRemoved,rawRadiation,deposit,pressure,counts,mean]

theorem raw_law (d : Calibrated) (h : Kinetic.Packed P C L u) :
    ∀ᵐ y ∂Species.μ, rawLaw d P (rotate R u) y = rawLaw d P u (y.1,R y.2) := by
  filter_upwards [rotate_ae R u,physical_ae R h] with y m n
  have r {a b : ℝ} (v : Profile a b) : v.density (R y.2) = v.density y.2 :=
    v.window.radial _ _ (R.norm_map _)
  have g : Window.alphaGate (R y.2) = Window.alphaGate y.2 := by simp [Window.alphaGate,shellK]
  simp only [rawLaw,m,n,removed,deposit,fast,mean,counts,gate,Reaction.place,r,g]

theorem raw_slot (d : Calibrated) (h : Kinetic.Packed P C L u) (i : Fin 6) :
    ∀ᵐ x ∂volume, rawLaw d P (rotate R u) (i,x) = rawLaw d P u (i,R x) :=
  species_ae (raw_law R d h) i

open Change Change.Comparison

/-- The weighted comparison constant is uniform in the rotation of the first
cell, including when the two densities and their laws use a.e. versions. -/
theorem comparison (P : Parameters) (d : Calibrated) (C L : ℝ) (pc : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (R : Space ≃ₗᵢ[ℝ] Space) {ε : ℝ} {V : Fin 6 → ℝ → ℝ} {u v : Cell}
      {F G Q Z : Fin 6 → Space → ℝ},
    (∀ i, Variation.Weight ε (V i)) → 0 < ε → ε ≤ 1 →
    Kinetic.Packed P C L u → Kinetic.Packed P C L v →
    (∀ i, F i =ᵐ[volume] Comparison.slot u i) → (∀ i, G i =ᵐ[volume] Comparison.slot v i) →
    (∀ i, Q i =ᵐ[volume] output d P u i) → (∀ i, Z i =ᵐ[volume] output d P v i) →
    Comparison.gap V (fun i => Q i ∘ R) Z ≤ K * Comparison.gap V (fun i => F i ∘ R) G := by
  obtain ⟨K,p,h⟩ := Comparison.representatives P d C L pc
  refine ⟨K,p,?_⟩
  intro R ε V u v F G Q Z hV pe le a b f g q z
  apply h hV pe le (packed R a) b _ g _ z
  · intro i
    filter_upwards [R.measurePreserving.quasiMeasurePreserving.ae (f i),rotate_slot R u i]
      with x hx e
    exact hx.trans e.symm
  intro i
  filter_upwards [R.measurePreserving.quasiMeasurePreserving.ae (q i),raw_slot R d a i]
    with x hx e
  exact hx.trans e.symm

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Sheet
