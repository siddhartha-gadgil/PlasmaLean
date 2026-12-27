/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutCollar

/-! # Exact normalized volumes through both prescribed pressure faces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace Cuts


variable {A O E B : Set Space}

/-- Radius is the enclosed volume fraction. No magnetic invariance is
required at intermediate cuts. B is a single buffered inner region. -/
structure Nested (A O E B : Set Space) (U : ℝ → Set Space) : Prop where
  inner : 0 < volume.real A
  middle : volume.real A < volume.real O
  outer : volume.real O < volume.real E
  reg : ∀ r ∈ Icc (0:ℝ) 1, Regular (U r)
  mono : MonotoneOn U (Icc 0 1)
  size : ∀ r ∈ Icc (0:ℝ) 1, volume.real (U r) = r * volume.real E
  zero : U 0 = ∅
  first : U (volume.real A / volume.real E) = A
  second : U (volume.real O / volume.real E) = O
  last : U 1 = E
  small : ∀ r ∈ Icc (0:ℝ) 1, r * volume.real E ≤ volume.real A/2 → U r ⊆ B

theorem nested (a : Regular A) (o : Regular O) (e : Regular E) (b : Regular B)
    (ba : B ⊆ A) (ao : A ⊆ O) (oe : O ⊆ E)
    (pa : 0 < volume.real A) (ma : volume.real A < volume.real O)
    (mo : volume.real O < volume.real E) (pb : volume.real A/2 < volume.real B) :
    ∃ U, Nested A O E B U := by
  have c := ((sweep_chain empty b (empty_subset _)).join
    (sweep_chain b a ba)).join ((sweep_chain a o ao).join (sweep_chain o e oe))
  let P := fun S => (Sweep ∅ B S ∨ Sweep B A S) ∨ Sweep A O S ∨ Sweep O E S
  have anchor : P A := Or.inl (Or.inr (sweep_chain b a ba).right)
  have outer : P O := Or.inr (Or.inl (sweep_chain a o ao).right)
  have mid : P B := Or.inl (Or.inl (sweep_chain empty b (empty_subset _)).right)
  have pe := pa.trans (ma.trans mo)
  have po := pa.trans ma
  have ae := ma.trans mo
  let R := volume.real A / volume.real E
  let S := volume.real O / volume.real E
  have hr : R * volume.real E = volume.real A := div_mul_cancel₀ _ pe.ne'
  have hs : S * volume.real E = volume.real O := div_mul_cancel₀ _ pe.ne'
  have r0 : 0 < R := div_pos pa pe
  have rs : R < S := div_lt_div_of_pos_right ma pe
  have s1 : S < 1 := (div_lt_one pe).mpr mo
  have choose (r : ℝ) : ∃ X, r ∈ Icc (0:ℝ) 1 →
      P X ∧ volume.real X = r * volume.real E ∧ (r = 0 → X = ∅) ∧
      (r = R → X = A) ∧ (r = S → X = O) ∧ (r = 1 → X = E) := by
    by_cases h : r ∈ Icc (0:ℝ) 1
    · by_cases z : r = 0
      · exact ⟨∅,fun _ => ⟨c.left,by simp [z],fun _ => rfl,by grind,by grind,by grind⟩⟩
      by_cases x : r = R
      · exact ⟨A,fun _ => ⟨anchor,by rw [x,hr],by grind,fun _ => rfl,by grind,by grind⟩⟩
      by_cases y : r = S
      · exact ⟨O,fun _ => ⟨outer,by rw [y,hs],by grind,by grind,fun _ => rfl,by grind⟩⟩
      by_cases j : r = 1
      · exact ⟨E,fun _ => ⟨c.right,by rw [j,one_mul],by grind,by grind,by grind,fun _ => rfl⟩⟩
      obtain ⟨X,hx,w⟩ := c.onto (r * volume.real E)
        ⟨by simpa using mul_nonneg h.1 pe.le,mul_le_of_le_one_left pe.le h.2⟩
      exact ⟨X,fun _ => ⟨hx,w,by grind,by grind,by grind,by grind⟩⟩
    exact ⟨∅,fun h' => (h h').elim⟩
  choose U hu using choose
  have size (r) (h : r ∈ Icc (0:ℝ) 1) := (hu r h).2.1
  refine ⟨U,pa,ma,mo,fun r h => (c.range _ (hu r h).1).2.2,?_,size,
    (hu 0 (by simp)).2.2.1 rfl,
    (hu R ⟨r0.le,(rs.trans s1).le⟩).2.2.2.1 rfl,
    (hu S ⟨(r0.trans rs).le,s1.le⟩).2.2.2.2.1 rfl,
    (hu 1 (by simp)).2.2.2.2.2 rfl,?_⟩
  · intro x hx y hy h
    rcases h.eq_or_lt with rfl|lt
    · exact le_rfl
    apply c.ordered (hu x hx).1 (hu y hy).1
    rw [size x hx,size y hy]
    exact mul_lt_mul_of_pos_right lt pe
  intro x hx h
  apply c.ordered (hu x hx).1 mid
  rw [size x hx]
  exact h.trans_lt pb


variable {U : ℝ → Set Space}

theorem Nested.buffer (n : Nested A O E B U) {r δ : ℝ}
    (hr : 0 ≤ r) (hd : 0 ≤ δ) (h : r+δ ≤ volume.real A / volume.real E / 2) :
    U (min 1 (r+δ)) \ U (max 0 (r-δ)) ⊆ B := by
  have pe := n.inner.trans (n.middle.trans n.outer)
  refine sdiff_subset.trans (n.small _ ⟨le_min zero_le_one (by linarith),min_le_left _ _⟩ ?_)
  have hi := (le_div_iff₀ pe).mp (show 2*(r+δ) ≤ volume.real A / volume.real E by linarith)
  linarith [mul_le_mul_of_nonneg_right (min_le_right 1 (r+δ)) pe.le]

theorem Nested.edge (n : Nested A O E B U) {r δ : ℝ}
    (hr : r ≤ 1) (hd : 0 ≤ δ) (h : volume.real A / volume.real E ≤ r-δ) :
    U (min 1 (r+δ)) \ U (max 0 (r-δ)) ⊆ E \ A := by
  have pe := n.inner.trans (n.middle.trans n.outer)
  have x := div_pos n.inner pe
  have y := (div_lt_one pe).mpr (n.middle.trans n.outer)
  have z : U (min 1 (r+δ)) ⊆ E := by
    rw [← n.last]
    exact n.mono ⟨le_min zero_le_one (by linarith),min_le_left _ _⟩ (by simp) (min_le_left _ _)
  have w : A ⊆ U (max 0 (r-δ)) := by
    rw [← n.first]
    exact n.mono ⟨x.le,y.le⟩ ⟨le_max_left _ _,max_le zero_le_one (by linarith)⟩
      (h.trans (le_max_right _ _))
  exact sdiff_subset_sdiff z w

theorem Nested.band (n : Nested A O E B U) {s t : ℝ} (hs : 0 ≤ s) (st : s ≤ t)
    (ht : t ≤ 1) :
    volume.real (U t \ U s) = (t-s)*volume.real E := by
  have x : s ∈ Icc (0:ℝ) 1 := ⟨hs,st.trans ht⟩
  have y : t ∈ Icc (0:ℝ) 1 := ⟨hs.trans st,ht⟩
  rw [measureReal_sdiff (n.mono x y st) (n.reg _ x).op.measurableSet
    (n.reg _ y).bd.measure_lt_top.ne,n.size _ x,n.size _ y,sub_mul]

end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
