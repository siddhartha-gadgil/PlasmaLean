/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedRegion
public import PlasmaLean.Design.CircularMovingGraphRelColumnRadialCost

/-! # Entropy at launch including all three jumps of the seed profile -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Absorption
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff
open Planar Flight.Species Rel.Kernel Kernel.Local.Reaction Translate
open scoped NNReal

namespace Start
variable {η ε P M A Z : ℝ} {q : Fin 6 → ℝ} {l r : Seed q}

def zone (Z η : ℝ) :=
  Icc (-Z-η) (-Z+η) ∪ Icc (-η) η ∪ Icc (Z-η) (Z+η)

def jumps (Z η M : ℝ) := (zone Z η).indicator (fun _ => 2*M/η)

theorem same {x y : ℝ} (a : |y-x| < η) (h : x ∉ zone Z η) :
    (|x| ≤ Z ↔ |y| ≤ Z) ∧ (x < 0 ↔ y < 0) := by
  simp only [zone,mem_union,mem_Icc,not_or,not_and_or] at h
  rw [abs_lt] at a
  rw [abs_le,abs_le]
  rcases h with ⟨⟨h₁|h₁,h₂|h₂⟩,h₃|h₃⟩ <;> constructor <;> constructor <;>
    intro g <;> first | linarith | constructor <;> linarith

theorem jump_nonneg (p : 0 < η) (m : 0 ≤ M) (Z x : ℝ) :
    0 ≤ jumps Z η M x := indicator_nonneg (fun _ _ => by positivity) _

theorem jump_cost (p : 0 < η) (m : 0 ≤ M) (Z : ℝ) :
    Integrable (jumps Z η M) ∧ (∫ z, jumps Z η M z) ≤ 12*M := by
  have k : IsCompact (zone Z η) := (isCompact_Icc.union isCompact_Icc).union isCompact_Icc
  refine ⟨(integrableOn_const k.measure_lt_top.ne).integrable_indicator k.measurableSet,?_⟩
  rw [jumps,integral_indicator k.measurableSet,setIntegral_const,smul_eq_mul]
  have a : volume.real (zone Z η) ≤ 6*η := by
    refine (measureReal_union_le _ _).trans ?_
    refine (add_le_add (measureReal_union_le _ _) le_rfl).trans ?_
    simp only [Real.volume_real_Icc, max_eq_left (show 0 ≤ -Z+η-(-Z-η) by linarith),
      max_eq_left (show 0 ≤ η- -η by linarith), max_eq_left (show 0 ≤ Z+η-(Z-η) by linarith)]
    linarith
  exact (mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ 2*M/η)).trans_eq
    (by field_simp; ring)

def Slope (l : Seed q) (i : Fin 6) (A : ℝ) :=
  ∀ x y : Space, |l.val (i,y)-l.val (i,x)| ≤ A*‖y-x‖

theorem profile {i : Fin 6} (p : 0 < η) (a : 0 ≤ A)
    (lm : ∀ y, l.val y ≤ M) (rm : ∀ y, r.val y ≤ M)
    (sl : Slope l i A) (sr : Slope r i A)
    {x y : Y} (z : |y.1-x.1| < η) (d : ‖y.2-x.2‖ < η) :
    |increment η (seedProfile l r Z i) (x,y)| ≤ A + jumps Z η M x.1 := by
  rw [increment,abs_div,abs_of_pos p,div_le_iff₀ p]
  by_cases h : x.1 ∈ zone Z η
  · rw [jumps,indicator_of_mem h,add_mul,div_mul_cancel₀ _ p.ne']
    have u := seedProfile_bound lm rm Z i x
    have v := seedProfile_bound lm rm Z i y
    rw [Real.norm_eq_abs] at u v
    exact (abs_sub _ _).trans (by dsimp; nlinarith)
  rw [jumps,indicator_of_notMem h,add_zero]
  obtain ⟨e,b⟩ := same z h
  simp only [seedProfile,← e,← b]
  split_ifs
  · exact (sl _ _).trans (mul_le_mul_of_nonneg_left d.le a)
  · exact (sr _ _).trans (mul_le_mul_of_nonneg_left d.le a)
  simp [mul_nonneg a p.le]

def line (Z η M A P : ℝ) (z : ℝ) :=
  2*((P*A+P+1)*beta z + P*jumps Z η M z)

def cost (M A P : ℝ) :=
  2*((P*A+P+1)*(∫ z, beta z) + P*(12*M)) * Radial.outer P

theorem majorant {u : ℝ → ℝ} (c : Radial.Cost ε P u) (p : 0 < η)
    (m : 0 ≤ M) (a : 0 ≤ A) (b : 0 < P) (Z : ℝ) :
    Integrable (fun x : Y => line Z η M A P x.1 * Radial.portion P u x.2) ∧
    (∫ x : Y, line Z η M A P x.1 * Radial.portion P u x.2) ≤ cost M A P * (1+log (1/ε)) := by
  obtain ⟨j,h⟩ := jump_cost p m Z
  have l := beta_integrable.const_mul (P*A+P+1)
  have r := j.const_mul P
  refine ⟨((l.add r).const_mul 2).mul_prod (c.fin P),?_⟩
  rw [Measure.volume_eq_prod,integral_prod_mul, cost,mul_assoc]
  have nn : 0 ≤ ∫ z, beta z := integral_nonneg fun z => (beta_pos z).le
  apply mul_le_mul _ c.total _ (by positivity)
  · unfold line
    rw [integral_const_mul,integral_add l r,integral_const_mul,integral_const_mul]
    gcongr
  exact integral_nonneg fun x => indicator_nonneg (fun y _ => c.pos _ (norm_nonneg y)) x

local instance : (volume : Measure Y).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure Space)).IsAddHaarMeasure
  infer_instance

theorem mass {f : Y × Y → ℝ} {h : Y → ℝ} (p : 0 < η) (k : Integrable h)
    (pos : ∀ x, 0 ≤ h x)
    (b : ∀ x, f x ≤ h x.1 * rectangle η η (x.2-x.1)) :
    (∫ x, f x) ≤ ∫ x, h x := by
  by_cases m : Integrable f
  · rw [Measure.volume_eq_prod,integral_prod f m]
    apply integral_mono_ae m.integral_prod_left k
    filter_upwards [m.prod_right_ae] with x hx
    have i := (rectangle_integrable p p).comp_sub_right x
    apply (integral_mono hx (i.const_mul (h x)) (fun y => b (x,y))).trans_eq
    rw [integral_const_mul,integral_sub_right_eq_self,rectangle_integral p p,mul_one]
  rw [integral_undef m]
  exact integral_nonneg pos

theorem factored {u v : ℝ → ℝ} (c : Radial.Cost ε P u) (p : 0 < η)
    (m : 0 ≤ M) (b : 0 < P) {z : ℝ} {x : Space}
    (h : 0 < ‖x‖) (t : ‖x‖ ≤ P) (f : v ‖x‖ = u ‖x‖ * ‖x‖)
    {d R : ℝ} (j : |d| ≤ A + jumps Z η M z)
    (r : ‖x‖ * |R⁻¹| ≤ P+1) :
    2 * beta z * v ‖x‖ * phi R d ≤ line Z η M A P z * Radial.portion P u x := by
  have l := (beta_pos z).le
  have k : beta z ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (sqrt_nonneg _))
  have n := jump_nonneg p m Z z
  have w := c.pos _ h.le
  rw [Radial.portion,indicator_of_mem (mem_ball_zero_iff.mpr (by linarith : ‖x‖ < 3*P)),f]
  have g : ‖x‖ * phi R d ≤ P * (A+jumps Z η M z) + (P+1) := by
    apply (mul_le_mul_of_nonneg_left (phi_le R d) h.le).trans
    rw [mul_add]
    exact add_le_add (mul_le_mul t j (abs_nonneg _) b.le) r
  unfold line
  linear_combination 2*beta z*u ‖x‖*g + 2*P*jumps Z η M z*u ‖x‖*k

theorem estimate {u v : ℝ → ℝ} {R : Y → ℝ} {W : Y × Y → ℝ} {i : Fin 6}
    (c : Radial.Cost ε P u) (p : 0 < η) (m : 0 ≤ M) (a : 0 ≤ A)
    (b : 0 < P)
    (lm : ∀ y, l.val y ≤ M) (rm : ∀ y, r.val y ≤ M)
    (sl : Slope l i A) (sr : Slope r i A) (Z : ℝ)
    (f : ∀ t, 0 < t → v t = u t * t)
    (j : ∀ x : Y, η ≤ ‖x.2‖ → ‖x.2‖ ≤ P → ‖x.2‖ * |(R x)⁻¹| ≤ P+1)
    (n : ∀ x, 0 ≤ W x)
    (h : ∀ x, W x ≠ 0 → ‖x.1.2‖ ∈ Icc η P)
    (d : ∀ x, W x ≤ 2 * beta x.1.1 * v ‖x.1.2‖ * rectangle η η (x.2-x.1)) :
    (∫ x, W x * phi (R x.1) (increment η (seedProfile l r Z i) x)) ≤
      cost M A P * (1+log (1/ε)) := by
  obtain ⟨fin,total⟩ := majorant c p m a b Z
  have pos (x : Y) : 0 ≤ line Z η M A P x.1 * Radial.portion P u x.2 := by
    apply mul_nonneg _ (indicator_nonneg (fun y _ => c.pos _ (norm_nonneg y)) x.2)
    have := beta_pos x.1
    have := jump_nonneg p m Z x.1
    unfold line
    positivity
  apply le_trans _ total
  apply mass p fin pos
  intro x
  have y := rectangle_nonneg p p (x.2-x.1)
  by_cases nz : W x = 0
  · rw [nz,zero_mul]
    exact mul_nonneg (pos x.1) y
  have hd : ¬ (η ≤ ‖(x.2-x.1).1‖ ∨ η ≤ ‖(x.2-x.1).2‖) := by
    intro hx
    have t := d x
    rw [rectangle_off p p hx,mul_zero] at t
    exact nz (le_antisymm t (n x))
  push Not at hd
  have t := (h x nz)
  have z := lt_of_lt_of_le p t.1
  have g := profile (Z:=Z) (x:=x.1) (y:=x.2) p a lm rm sl sr
    (by simpa [Real.norm_eq_abs] using hd.1) hd.2
  refine (mul_le_mul_of_nonneg_right (d x) (show 0 ≤ phi _ _ by unfold phi; positivity)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (factored c p m b z t.2 (f _ z) g (j x.1 t.1 t.2)) y

theorem cost_nonneg (m : 0 ≤ M) (a : 0 ≤ A) (b : 0 < P) : 0 ≤ cost M A P := by
  have nn : 0 ≤ ∫ z, beta z := integral_nonneg fun z => (beta_pos z).le
  exact mul_nonneg (by positivity) (Radial.outer_nonneg _)

variable {e T Λ : ℝ} {S : Set Y} {W W' : ℝ → Y × Y → ℝ}
    {l r : Seed (charges e)} {i : Fin 6}

theorem test_bound (test : Test T η P Λ S W W') (t : 0 ≤ T)
    (m : 0 ≤ M) (a : 0 ≤ A) (b : 0 < P) (ep : 0 < ε) (le : ε ≤ 1)
    (lm : ∀ y, l.val y ≤ M) (rm : ∀ y, r.val y ≤ M)
    (sl : Slope l i A) (sr : Slope r i A) (Z : ℝ)
    {v : ℝ → ℝ} (kind : v = w ε ∨ v = fun _ => 1)
    (dom : Dominated T η v W) :
    initialIntegral l r Z i η W ≤ cost M A P * (1+log (1/ε)) ∧
    (∫ x, W 0 x * phi 1 (increment η (seedProfile l r Z i) x)) ≤
      cost M A P * (1+log (1/ε)) := by
  have ht : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,t⟩
  have g := test.band 0 ht
  have p := g.width
  have h : ∀ x, W 0 x ≠ 0 → ‖x.1.2‖ ∈ Icc η P := fun x hx =>
    ⟨by linarith [g.low x hx], g.high x hx⟩
  obtain ⟨u,c,f⟩ : ∃ u, Radial.Cost ε P u ∧ ∀ x, 0 < x → v x = u x * x := by
    rcases kind with rfl | rfl
    · exact ⟨_, Radial.singular_cost ep le b, fun x px => (div_mul_cancel₀ _ px.ne').symm⟩
    exact ⟨_, Radial.floor_cost ep le b, fun x px => (inv_mul_cancel₀ px.ne').symm⟩
  have j := fun (R : Y → ℝ) hj => estimate (R:=R) c p m a b lm rm sl sr Z f hj
    g.nonneg h (dom 0 ht)
  constructor
  · apply j (radius η)
    intro x hx _
    have z := lt_of_lt_of_le p hx
    rw [radius_eq p hx, abs_of_pos (inv_pos.mpr z), mul_inv_cancel₀ z.ne']
    linarith
  apply j (fun _ => 1)
  intro x _ hx
  simpa using hx.trans (le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num))

theorem smooth_slope (s : Seed q) (i : Fin 6)
    (c : ContDiff ℝ 1 (fun p => s.val (i,p))) : ∃ B : ℝ, 0 ≤ B ∧ Slope s i B := by
  let g := fun p => s.val (i,p)
  have k : HasCompactSupport g := HasCompactSupport.intro
    (s.compact.isCompact.image continuous_snd) fun x h =>
      (image_eq_zero_of_notMem_tsupport (f:=s.val) (x:=(i,x))) fun j => h ⟨(i,x),j,rfl⟩
  obtain ⟨B,m⟩ := (c.continuous_fderiv one_ne_zero).norm.bounded_above_of_compact_support
    (k.fderiv ℝ).norm
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro x y
  have d : ∀ p ∈ (univ : Set Space), ‖fderiv ℝ g p‖ ≤ max B 0 :=
    fun p _ => le_max_of_le_left ((le_abs_self _).trans (m p))
  rw [← Real.norm_eq_abs]
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => c.differentiable one_ne_zero p) d (mem_univ x) (mem_univ y)

theorem seed_cost (l r : Seed (charges e)) (i : Fin 6) (b : 0 < P)
    (cl : ContDiff ℝ 1 (fun p => l.val (i,p))) (cr : ContDiff ℝ 1 (fun p => r.val (i,p))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T η Λ ε : ℝ} {S : Set Y} {W W' : ℝ → Y × Y → ℝ}
      {v : ℝ → ℝ}, Test T η P Λ S W W' → 0 ≤ T → 0 < ε → ε ≤ 1 →
      (v = w ε ∨ v = fun _ => 1) → Dominated T η v W → ∀ Z,
      initialIntegral l r Z i η W ≤ C * (1+log (1/ε)) ∧
      (∫ x, W 0 x * phi 1 (increment η (seedProfile l r Z i) x)) ≤
        C * (1+log (1/ε)) := by
  obtain ⟨M,lm,rm⟩ := seedProfile_uniform l r
  obtain ⟨A,a,h⟩ := smooth_slope l i cl
  obtain ⟨B,_,j⟩ := smooth_slope r i cr
  have m := (l.nonneg (i,0)).trans (lm _)
  have n := a.trans (le_max_left A B)
  refine ⟨_,cost_nonneg m n b,?_⟩
  intro T η Λ ε S W W' v test t ep le kind dom Z
  exact test_bound test t m n b ep le lm rm
    (fun x y => (h x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    (fun x y => (j x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
    Z kind dom

end Start
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Absorption
