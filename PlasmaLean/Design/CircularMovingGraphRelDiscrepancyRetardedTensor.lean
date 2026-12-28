/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedSigned
public import PlasmaLean.Design.CircularMovingGraphRelColumnTensorTest

/-! # The separated-test version of the signed law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace
open Column Sheet Rel.Kernel.Local.Reaction
variable {t R : ℝ} {D : Set Space} {χ : Space → ℝ}
    {m : Fin 6 → ℝ} {rate : Fin 6 → ℝ → ℝ}
    {F Q F' Q' : Slots ℝ} {G G' : Slots Space} {init : Space → Cell}

/-- Individual kinetic law evaluated only on products. The launch is needed
on the portion where the spatial multiplier can be nonzero. -/
def TensorLaw (t R : ℝ) (D : Set Space) (m : Fin 6 → ℝ) (rate : Fin 6 → ℝ → ℝ)
    (F Q : Slots ℝ) (G : Slots Space) (χ : Space → ℝ) (init : Space → Cell) : Prop :=
  ∀ (a : Species.Momentum → ℝ), Kinetic.Probe a →
    ∀ ψ : ℝ × Space → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
    (∀ x, ψ (t,x) = 0) →
    (∀ z, z.1 ∈ Icc 0 t → ψ z ≠ 0 → z.2 ∈ D ∩ Function.support χ) →
    (∀ i, Integrable (equation m rate F Q G (Column.tensor ψ a) i) (phaseMeasure t R D)) ∧
    (∑ i, ∫ y, equation m rate F Q G (Column.tensor ψ a) i y ∂phaseMeasure t R D) =
      -(∫ x, integralTest a (init x) * ψ (0,x))

def kicks (m q : Fin 6 → ℝ) (E B : Spacetime → Space) (F : Slots ℝ) : Slots Space :=
  fun i y => F i y • (q i • (E y.1 + cross (Average.V (m i) y.2) (B y.1)))

def slots (f : Fin 6 → Spacetime → Space → ℝ) : Slots ℝ := fun i => Function.uncurry (f i)

theorem TensorLaw.sub (h : TensorLaw t R D m rate F Q G χ init)
    (h' : TensorLaw t R D m rate F' Q' G' χ init)
    {a : Species.Momentum → ℝ} (ca : Kinetic.Probe a)
    {ψ : ℝ × Space → ℝ} (s : ContDiff ℝ 2 ψ) (k : HasCompactSupport ψ)
    (v : ∀ x, ψ (t,x) = 0)
    (d : ∀ z, z.1 ∈ Icc 0 t → ψ z ≠ 0 → z.2 ∈ D ∩ Function.support χ) :
    (∀ i, Integrable (equation m rate (F-F') (Q-Q') (G-G') (Column.tensor ψ a) i)
      (phaseMeasure t R D)) ∧
    (∑ i, ∫ y, equation m rate (F-F') (Q-Q') (G-G') (Column.tensor ψ a) i y
      ∂phaseMeasure t R D) = 0 := by
  obtain ⟨i,b⟩ := h a ca ψ s k v d
  obtain ⟨i',b'⟩ := h' a ca ψ s k v d
  let φ := Column.tensor ψ a
  have e (j : Fin 6) : equation m rate (F-F') (Q-Q') (G-G') (Column.tensor ψ a) j =
      equation m rate F Q G φ j - equation m rate F' Q' G' φ j :=
    funext fun y => equation_sub m rate F Q F' Q' G G' φ j y
  refine ⟨fun j => by rw [e]; exact (i j).sub (i' j),?_⟩
  simp_rw [e, Pi.sub_apply]
  unfold φ
  simp_rw [fun j => integral_sub (i j) (i' j)]
  rw [Finset.sum_sub_distrib,b,b',sub_self]

theorem spacetime_plateau (t : ℝ) (cp : IsCompact D) :
    ∃ ζ : ℝ × Space → ℝ, ContDiff ℝ 2 ζ ∧ HasCompactSupport ζ ∧
      ∀ z ∈ Icc 0 t ×ˢ D, ζ =ᶠ[𝓝 z] (fun _ => 1) := by
  obtain ⟨L,l,h,_⟩ := exists_compact_between ((isCompact_Icc (a:=0) (b:=t)).prod cp)
    isOpen_univ (subset_univ _)
  obtain ⟨M,m,g,_⟩ := exists_compact_between l isOpen_univ (subset_univ _)
  obtain ⟨ζ,d,_,s,w⟩ := exists_contDiff_support_eq_eq_one_iff (n:=2)
    isOpen_interior l.isClosed g
  refine ⟨ζ,d,m.of_isClosed_subset (isClosed_tsupport _) ?_,fun z hz => ?_⟩
  · rw [tsupport,s]
    exact closure_minimal interior_subset m.isClosed
  filter_upwards [mem_interior_iff_mem_nhds.mp (h hz)] with x e
  exact (w x).mp e

def SmoothNormal (m : Fin 6 → ℝ) (b : Symbol) :=
  ∀ (w : Ray) (i : Fin 6), ContDiff ℝ ∞ (Retarded.multiplier m b w i)

theorem smooth_normal (pm : ∀ i, 0 < m i) {b : Symbol}
    (h : ∀ i w, ContDiff ℝ ∞ (b i w)) : SmoothNormal m b := by
  intro w i
  exact ((h i w).inner ℝ contDiff_const).div
    (contDiff_const.add ((Average.V_smooth (pm i)).inner ℝ contDiff_const))
      (fun p => (doppler (pm i) w p).ne')

theorem electric_normal (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (v : Space) :
    SmoothNormal m (Retarded.electric m q v) :=
  smooth_normal pm fun i _ => (contDiff_const (c := q i)).smul (contDiff_const.add
    (((Average.V_smooth (pm i)).inner ℝ contDiff_const).smul contDiff_const))

theorem magnetic_normal (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (v : Space) :
    SmoothNormal m (Retarded.magnetic m q v) :=
  smooth_normal pm fun i _ => (contDiff_const (c := q i)).smul
    ((crossBilinear v).contDiff.comp (Average.V_smooth (pm i)))
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
