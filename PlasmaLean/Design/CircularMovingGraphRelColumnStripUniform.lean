/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnStripBound

/-! # Two-point transport cost of a moving planar front -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.FrontPair
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species

variable {T σ η L R M P C : ℝ} {U : ℝ → Y → ℝ} {G : ℝ × Space → ℝ} {ρ : Space → ℝ}

/-- Uniform control with the flat and inverse quadratic weights, respectively. -/
def Uniform (T : ℝ) (A : ℝ → (Space → ℝ) → Pair → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
    (∀ η : ℝ, 0 < η → η ≤ c → Bound T C (A η (fun _ => 1))) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ η : ℝ, 0 < η → η ≤ c*ε →
      Bound T (C * (1+log (1/ε))) (A η (fun p => w ε ‖p‖)))

theorem one (a : |σ| = 1) (t : 0 ≤ T) (r : 0 ≤ R) (s : P + 1 ≤ R)
    (u : Measurable (Function.uncurry U)) (g : ContDiff ℝ 1 G) (k : HasCompactSupport G)
    (h : Kato.Strips T R σ (delta U G)) :
    Uniform T (fun η ρ => term σ P η ρ U) := by
  obtain ⟨L,l,n⟩ := regular g k
  obtain ⟨c,C,b,d,e,f⟩ := h 2 (by norm_num)
  have := rate_pos
  have := flat_pos l R
  have := singular_pos l r
  refine ⟨min 1 c,(1+rateFactor)*C + 2*T*(flat L R + singular L R),
    by positivity,by positivity,?_,?_⟩
  · intro η p q
    obtain ⟨x,y⟩ := le_min_iff.mp q
    have j := term_bound x p (weight_unit η L r) l n a s t u (e η p y)
    exact ⟨j.1,j.2.trans (by gcongr; linarith)⟩
  intro ε i o η p q
  have y : η ≤ c*ε := q.trans (by gcongr; exact min_le_right _ _)
  have x : η ≤ ε := q.trans (mul_le_of_le_one_left i.le (min_le_left _ _))
  have j := term_bound (x.trans o) p (weight_inverse i o l r x) l n a s t u (f ε i o η p y)
  have g := log_nonneg ((one_le_div i).mpr o)
  refine ⟨j.1,j.2.trans ?_⟩
  rw [add_mul _ _ (1+log (1/ε)),mul_assoc (2*T)]
  exact add_le_add (le_mul_of_one_le_right (by positivity) (by linarith))
    (by gcongr; linarith)

def joint (P η : ℝ) (ρ : Space → ℝ) (U : ℝ → Y → ℝ) (z : Pair) :=
  Change.strip η (left z).1 * base P η ρ U z

theorem combine {A B : ℝ} (p : 0 < η) (u : Measurable (Function.uncurry U))
    (v : Measurable ρ) (n : ∀ x, 0 ≤ ρ x)
    (a : Bound T A (term (-1) P η ρ U)) (b : Bound T B (term 1 P η ρ U)) :
    Bound T (A+B) (joint P η ρ U) := by
  have m : Bound T (A+B) (fun z => term (-1) P η ρ U z + term 1 P η ρ U z) :=
    ⟨a.1.add b.1,by rw [integral_add a.1 b.1]; exact add_le_add a.2 b.2⟩
  refine m.mono ?_ (fun z => mul_nonneg (strip_nonneg _ _) (base_pos p n z)) ?_ le_rfl
  · have j : Measurable (Change.strip η) :=
      Measurable.ite ((measurableSet_le (by fun_prop : Measurable (fun x : ℝ × ℝ => |x.2-x.1|)) (measurable_const (a:=η))).union
        (measurableSet_le (by fun_prop : Measurable (fun x : ℝ × ℝ => |x.2+x.1|)) (measurable_const (a:=η)))) measurable_const measurable_const
    exact (j.comp (by unfold left; fun_prop : Measurable (fun z : Pair => (left z).1))).mul
      (base_meas P η u v)
  intro z
  unfold term joint
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (base_pos p n z)
  generalize (left z).1 = x
  simp only [Change.strip,flag,neg_one_mul,one_mul,sub_neg_eq_add,abs_sub_comm x.2 x.1,
    add_comm x.2 x.1]
  split_ifs <;> norm_num
  tauto

theorem together (u : Measurable (Function.uncurry U))
    (x : Uniform T (fun η ρ => term (-1) P η ρ U))
    (y : Uniform T (fun η ρ => term 1 P η ρ U)) :
    Uniform T (fun η ρ => joint P η ρ U) := by
  obtain ⟨a,A,b,c,d,e⟩ := x
  obtain ⟨i,I,j,k,l,m⟩ := y
  refine ⟨min a i,A+I,by positivity,by positivity,?_,?_⟩
  · intro η p q
    exact combine p u measurable_const (fun _ => zero_le_one)
      (d η p ((le_min_iff.mp q).1)) (l η p ((le_min_iff.mp q).2))
  intro ε r s η p q
  rw [add_mul]
  exact combine p u ((weight_continuous r).comp continuous_norm).measurable
    (fun _ => Compensated.wp _ _) (e ε r s η p (q.trans (by gcongr; exact min_le_left _ _)))
    (m ε r s η p (q.trans (by gcongr; exact min_le_right _ _)))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.FrontPair
