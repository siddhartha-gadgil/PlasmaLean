/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteReviewLiftBound
public import PlasmaLean.Design.CircularMovingGraphWallFiniteAuditSmall

/-! # A single common chart for the nonlinear comparison with arbitrary windows -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Audit
open FiniteLift WallVacuum

namespace Custom

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {V X Y Z : Space → Space} {f g : Label}

variable {γ h L : ℝ}

variable {T S Φ : Space ≃ₜ Space}

namespace Collars
open Reduced Material

include u in
/-- The same pair of fixed collars supplies both the chart and the cubic remainder budget. -/
theorem small_lift (t₀ : Collars Ψ i o W) (c : Compatible v H W μ p q L) :
    ∃ δ > (0:ℝ), ∀ f g : Label, Fourth f → Fourth g →
      size 4 f + size 4 g ≤ δ →
      let V := t₀.lift (f,g)
      ∃ Φ, Motion i o Ψ W f g V Φ ∧
      ∃ h : ℝ, Size V h ∧ h ≤ 1 ∧ 2*(2+L)*h ≤ 1/8 ∧
        ∀ E ≥ (0:ℝ), i.loadHalf f + o.loadHalf g ≤ C * E →
          weight v W * (cubic L*h^3) ≤ E/8 := by
  obtain ⟨d,pd,t⟩ := charts
  obtain ⟨A,a,pair⟩ := t₀.lifted u.reg
  have pe := weight_nonneg v W
  have k := c.1
  have pc := u.pos
  have non := cubic_nonneg k
  obtain ⟨x,px,dx⟩ := exists_pos_mul_lt (lt_min pd one_pos) A
  obtain ⟨y,py,dy⟩ := exists_pos_mul_lt (by norm_num : (0:ℝ) < 1/8) (2*(2+L)*A)
  obtain ⟨z,pz,dz⟩ := exists_pos_mul_lt (by norm_num : (0:ℝ) < 1/8)
    (weight v W * cubic L * A * C)
  refine ⟨min x (min y z),lt_min px (lt_min py pz),?_⟩
  intro f g cf cg small
  obtain ⟨i₁,i₂,i₃⟩ := (show size 4 f + size 4 g ≤ x ∧ size 4 f + size 4 g ≤ y ∧
    size 4 f + size 4 g ≤ z by simpa [le_min_iff] using small)
  let V := t₀.lift (f,g)
  obtain ⟨h,cv,_,w,fi,fo,_,sz,_,r,m⟩ := pair f g cf cg
  have sh : Size V h := fun u =>
    ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans (sz u),
      (le_add_of_nonneg_left (norm_nonneg _)).trans (sz u)⟩
  obtain ⟨l,l'⟩ := le_min_iff.mp (r.trans ((mul_le_mul_of_nonneg_left i₁ a.le).trans dx.le))
  obtain ⟨Φ,chart⟩ := t l cv sh w.supp
  refine ⟨Φ,⟨cv,w,fi,fo,chart⟩,h,sh,l',?_,?_⟩
  · refine (mul_le_mul_of_nonneg_left (r.trans (mul_le_mul_of_nonneg_left i₂ a.le))
      (show 0 ≤ 2*(2+L) by positivity)).trans ?_
    linarith only [dy]
  intro E e field
  have t := mul_le_mul_of_nonneg_left m (mul_nonneg pe non)
  have b := (mul_le_mul_of_nonneg_left i₃ (show 0 ≤ weight v W * cubic L * A * C by positivity)
    ).trans dz.le
  have h₀ := size_nonneg 4 f
  have h₁ := size_nonneg 4 g
  have h₂ := mul_le_mul_of_nonneg_left field
    (show 0 ≤ weight v W * cubic L * (A * (size 4 f + size 4 g)) by positivity)
  linarith only [t,h₂,mul_le_mul_of_nonneg_right b e]

/-- The graph chart can be made as small as needed in the uniform norm,
while keeping the estimates that absorb all nonlinear remainders. -/
theorem trial (t₀ : Collars Ψ i o W) (u : WallData v H μ p q b i o U J D W Ψ C)
    (pm : 0 ≤ μ) (pp : 0 ≤ p) (pq : 0 ≤ q) {ε : ℝ} (pe : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ f g : Label, Fourth f → Fourth g →
      distance f g ≤ δ → let V := t₀.lift (f,g)
      ∃ Φ, Motion i o Ψ W f g V Φ ∧ Size V 1 ∧ Size V ε ∧
        TrialBound v H V μ p q W f g i o C := by
  obtain ⟨L,c,k⟩ := ((compatible u).and (eventually_ge_atTop (1/ε))).exists
  obtain ⟨δ,p,t⟩ := small_lift u t₀ c
  refine ⟨δ,p,?_⟩
  intro f g cf cg small
  let V := t₀.lift (f,g)
  obtain ⟨Φ,w,h,sz,b,tiny,pay⟩ := t f g cf cg small
  have lb : 1 ≤ L*ε := (div_le_iff₀ pe).mp k
  have l : h ≤ ε := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*(2+L) by have := c.1; positivity)
    linarith only [tiny,lb,pe]
  have bound (r : ℝ) (m : h ≤ r) : Size V r :=
    fun x => ⟨(sz x).1.trans m,(sz x).2.trans m⟩
  refine ⟨Φ,w,bound 1 b,bound ε l,?_⟩
  intro γ pg r
  obtain ⟨n,_,half⟩ := r.estimate u w.wall
  refine ⟨n,r.internal_nonneg pg pm pp pq w.map.pos,half,?_⟩
  have row := add_nonneg (weightedRow_nonneg i f) (weightedRow_nonneg o g)
  linarith only [combined u w.wall w.smooth sz w.map.pos r pg c b tiny,pay _ n half,row]

end Collars

end Custom
end Audit
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
