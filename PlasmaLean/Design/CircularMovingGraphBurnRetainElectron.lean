/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnRetainCooling

/-! # Autonomous electron mixture with unit count -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Retain
open MeasureTheory Set Fields
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Bosch


namespace Stock
def hotLoss (s : Stock) := s.D/(40-s.u)
def coldLoss (s : Stock) := (s.B+s.C)/(s.u-10)
def source (s : Stock) (w h c : ℝ) := s.hotLoss*(h-w)+s.coldLoss*(c-w)

theorem Bounds.positive {s : Stock} (h : s.Bounds) : 0 ≤ s.hotLoss ∧ 0 ≤ s.coldLoss :=
  ⟨div_nonneg h.heating (by linarith [h.temp.2]),
    div_nonneg (add_nonneg h.radiation.1 (by linarith [h.cooling.1])) (by linarith [h.temp.1])⟩

theorem Bounds.electron {s : Stock} (h : s.Bounds) : s.source s.u 40 10 = s.D-s.B-s.C := by
  unfold source hotLoss coldLoss
  rw [div_mul_cancel₀ _ (by linarith [h.temp.2] : 40-s.u ≠ 0),
    show 10-s.u = -(s.u-10) by ring,mul_neg,
    div_mul_cancel₀ _ (by linarith [h.temp.1] : s.u-10 ≠ 0)]
  ring
end Stock

variable {T q : ℝ} {hT : T ∈ Icc 15 15.01}
  {u v : ℝ → Space → ℝ} {x : ℝ → Stock}

def loss (s : Stock) := s.hotLoss+s.coldLoss
private theorem affine (s : Stock) (w h c : ℝ) :
    s.source w h c = s.source 0 h c - loss s * w := by
  unfold Stock.source loss
  ring

private theorem controller (cell : Pulse hT q u v x) (hot cold : ℝ) :
    ContinuousOn (fun t => loss (x t)) I ∧
    ContinuousOn (fun t => (x t).source 0 hot cold) I := by
  have b := cell.bounds
  have cu : ContinuousOn (fun t => (x t).u) I :=
    fun t ht => (cell.dynamics t ht).electrons.continuousAt.continuousWithinAt
  have cf : ContinuousOn (fun t => (x t).fast) I :=
    fun t ht => (cell.dynamics t ht).fast.continuousAt.continuousWithinAt
  have cs : ContinuousOn (fun t => (x t).WF) I :=
    fun t ht => (cell.dynamics t ht).stock.continuousAt.continuousWithinAt
  have cd : ContinuousOn (fun t => (x t).D) I := by unfold Stock.D Stock.J; fun_prop
  have cm : ContinuousOn (fun t => (x t).B+(x t).C) I :=
    cell.totalCooling
  have p : ContinuousOn (fun t => (x t).hotLoss) I :=
    cd.div (continuousOn_const.sub cu) (fun t ht => by linarith [(b t ht).temp.2])
  have r : ContinuousOn (fun t => (x t).coldLoss) I :=
    cm.div (cu.sub continuousOn_const) (fun t ht => by linarith [(b t ht).temp.1])
  exact ⟨p.add r,(p.mul continuousOn_const).add (r.mul continuousOn_const)⟩

/-- One nonnegative coefficient in the electron relaxation law. -/
structure Weight (x : ℝ → Stock) (initial hot cold : ℝ) (w : ℝ → ℝ) : Prop where
  start : w 0 = initial
  pos : ∀ t ∈ Icc 0 10, 0 ≤ w t
  rate : ∀ t ∈ Icc 0 10, HasDerivAt w ((x t).source (w t) hot cold) t

theorem weight_exists (cell : Pulse hT q u v x)
    {a h c : ℝ} (pa : 0 ≤ a) (ph : 0 ≤ h) (pc : 0 ≤ c) :
    ∃ w, Weight x a h c w := by
  obtain ⟨l,m⟩ := controller cell h c
  let g := fun t : ℝ => min 10 (max 0 t)
  have cg : Continuous g := by unfold g; fun_prop
  have gi (t) : g t ∈ Icc 0 10 :=
    ⟨le_min (by norm_num : (0:ℝ) ≤ 10) (le_max_left _ _), min_le_left _ _⟩
  let L := fun t => loss (x (g t))
  let F := fun t => (x (g t)).source 0 h c
  have cl : Continuous L := l.comp_continuous cg gi
  have cf : Continuous F := m.comp_continuous cg gi
  have pf (t) : 0 ≤ F t := by
    have b := cell.bounds _ (gi t)
    simp only [F, Stock.source, sub_zero]
    exact add_nonneg (mul_nonneg b.positive.1 ph) (mul_nonneg b.positive.2 pc)
  let A := fun t => ∫ s in (0:ℝ)..t, L s
  have dA (t) : HasDerivAt A (L t) t :=
    intervalIntegral.integral_hasDerivAt_right (cl.intervalIntegrable 0 t)
      cl.stronglyMeasurable.stronglyMeasurableAtFilter cl.continuousAt
  have ca : Continuous A := continuous_iff_continuousAt.mpr fun t => (dA t).continuousAt
  let B := fun t => Real.exp (A t) * F t
  have cb : Continuous B := ca.rexp.mul cf
  let w := fun t => Real.exp (-A t) * (a + ∫ s in (0:ℝ)..t, B s)
  refine ⟨w, by simp [w,A], ?_, ?_⟩
  · intro t ht
    exact mul_nonneg (Real.exp_pos _).le (add_nonneg pa
      (intervalIntegral.integral_nonneg ht.1 fun s _ => mul_nonneg (Real.exp_pos _).le (pf s)))
  intro t ht
  have db := intervalIntegral.integral_hasDerivAt_right (cb.intervalIntegrable 0 t)
    cb.stronglyMeasurable.stronglyMeasurableAtFilter cb.continuousAt
  rw [affine]
  convert (dA t).neg.exp.mul (db.const_add a) using 1
  have gt : g t = t := min_eq_right_iff.mpr (max_le (by norm_num : (0:ℝ) ≤ 10) ht.2) |>.trans
    (max_eq_right ht.1)
  simp only [Pi.neg_apply, w, B, F, L, gt]
  rw [← mul_assoc (Real.exp (-A t)) (Real.exp (A t)), ← Real.exp_add, neg_add_cancel,
    Real.exp_zero]
  ring

private theorem unique {f g : ℝ → ℝ} {h c : ℝ} (b : ∀ t ∈ Icc 0 10, (x t).Bounds)
    (init : f 0 = g 0)
    (df : ∀ t ∈ Icc 0 10, HasDerivAt f ((x t).source (f t) h c) t)
    (dg : ∀ t ∈ Icc 0 10, HasDerivAt g ((x t).source (g t) h c) t)
    {t : ℝ} (ht : t ∈ Icc 0 10) : f t = g t := by
  let r := fun s => (f s - g s)^2
  have dr (s) (hs : s ∈ Icc 0 10) : HasDerivAt r (-2 * loss (x s) * r s) s := by
    convert ((df s hs).sub (dg s hs)).pow 2 using 1
    rw [affine, affine (x s) (g s)]
    simp only [r, Pi.sub_apply]
    ring
  have m : AntitoneOn r (Icc 0 10) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
    · exact fun s hs => (dr s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (dr s (interior_subset hs)).differentiableAt.differentiableWithinAt
    intro s hs
    have h' := (b s (interior_subset hs)).positive
    rw [(dr s (interior_subset hs)).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (add_nonneg h'.1 h'.2)) (sq_nonneg _)
  have z := m (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  simp only [r, init, sub_self, zero_pow (by norm_num : 2 ≠ 0)] at z
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm z (sq_nonneg _)))

/-- Mixture coefficients in order of initial, heating and cooling profiles. -/
structure Mixture (x : ℝ → Stock) where
  a : ℝ → ℝ
  b : ℝ → ℝ
  c : ℝ → ℝ
  first : Weight x 1 0 0 a
  hot : Weight x 0 1 0 b
  cold : Weight x 0 0 1 c

namespace Mixture
variable (w : Mixture x)

/-- The mixture applied to three observables. -/
def combine (u v r t : ℝ) := w.a t*u + w.b t*v + w.c t*r

theorem initial (u v r : ℝ) : w.combine u v r 0 = u := by
  simp [combine, w.first.start, w.hot.start, w.cold.start]

theorem rate (u v r : ℝ) (t) (ht : t ∈ Icc 0 10) :
    HasDerivAt (w.combine u v r) ((x t).source (w.combine u v r t) v r) t := by
  convert (((w.first.rate t ht).mul_const u).add ((w.hot.rate t ht).mul_const v)).add
    ((w.cold.rate t ht).mul_const r) using 1
  · rfl
  unfold Stock.source combine
  ring

theorem count (cell : Pulse hT q u v x) {t} (ht : t ∈ I) : w.combine 1 1 1 t = 1 := by
  refine unique (g := fun _ => 1) cell.bounds (w.initial ..) (w.rate 1 1 1) ?_ ht
  intro s _
  simpa [Stock.source] using hasDerivAt_const s (1:ℝ)

theorem energy (cell : Pulse hT q u v x) {t} (ht : t ∈ I) : w.combine 22.5 40 10 t = (x t).u := by
  refine unique (g := fun s => (x s).u) cell.bounds
    ((w.initial ..).trans cell.initial.2.2.2.2.2.symm) (w.rate 22.5 40 10) ?_ ht
  intro s hs
  rw [(cell.bounds s hs).electron]
  exact (cell.dynamics s hs).electrons
end Mixture

variable {V : Type} [MeasurableSpace V] {ρ : Measure V} {E M P Q : V → ℝ}

private theorem combine_integral (w : Mixture x) {a b c : ℝ} (t : ℝ)
    (h : (∫ z, M z ∂ρ) = a) (j : (∫ z, P z ∂ρ) = b) (l : (∫ z, Q z ∂ρ) = c)
    (pa : a ≠ 0) (pb : b ≠ 0) (pc : c ≠ 0) :
    (∫ z, w.combine (M z) (P z) (Q z) t ∂ρ) = w.combine a b c t := by
  have i : Integrable M ρ := by by_contra hi; exact pa (h.symm.trans (integral_undef hi))
  have k : Integrable P ρ := by by_contra hi; exact pb (j.symm.trans (integral_undef hi))
  have m : Integrable Q ρ := by by_contra hi; exact pc (l.symm.trans (integral_undef hi))
  have e : Integrable (fun z => w.a t * M z + w.b t * P z) ρ :=
    (i.const_mul _).add (k.const_mul _)
  unfold Mixture.combine
  rw [integral_add e (m.const_mul _), integral_add (i.const_mul _) (k.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,h,j,l]


/-- Equation (7) and both moments, with the distribution given by the three
nonnegative time-dependent weights. The same weights work at every velocity. -/
structure Realizes (ρ : Measure V) (E M P Q : V → ℝ)
    (x : ℝ → Stock) (w : Mixture x) (g : ℝ → V → ℝ) : Prop where
  mixture : ∀ t z, g t z = w.combine (M z) (P z) (Q z) t
  initial : ∀ z, g 0 z = M z
  positive : ∀ t ∈ Icc 0 10, ∀ z, 0 ≤ g t z
  number : ∀ t ∈ Icc 0 10, (∫ z, g t z ∂ρ) = 1
  energy : ∀ t ∈ Icc 0 10, (∫ z, E z * g t z ∂ρ) = (x t).u
  relaxation : ∀ t ∈ Icc 0 10, ∀ z, HasDerivAt (fun s => g s z)
    ((x t).source (g t z) (P z) (Q z)) t

/-- Realize the homogeneous electron controller of any constructed cell. -/
theorem Pulse.electrons {V : Type} [MeasurableSpace V] {ρ : Measure V} {E M P Q : V → ℝ}
    (cell : Pulse hT q u v x)
    (init : Electron.Profile ρ E M 22.5) (hot : Electron.Profile ρ E P 40) (cold : Electron.Profile ρ E Q 10) :
    ∃ (w : Mixture x) (g : ℝ → V → ℝ), Realizes ρ E M P Q x w g := by
  obtain ⟨a,ha⟩ := weight_exists cell zero_le_one le_rfl le_rfl
  obtain ⟨b,hb⟩ := weight_exists cell le_rfl zero_le_one le_rfl
  obtain ⟨c,hc⟩ := weight_exists cell le_rfl le_rfl zero_le_one
  let w : Mixture x := ⟨a,b,c,ha,hb,hc⟩
  let g := fun t z => w.combine (M z) (P z) (Q z) t
  refine ⟨w,g,fun _ _ => rfl,fun z => w.initial _ _ _, ?_, ?_, ?_,
    fun t ht z => w.rate _ _ _ t ht⟩
  · intro t ht z
    exact add_nonneg (add_nonneg (mul_nonneg (ha.pos t ht) (init.pos z))
      (mul_nonneg (hb.pos t ht) (hot.pos z))) (mul_nonneg (hc.pos t ht) (cold.pos z))
  · intro t ht
    exact (combine_integral w t init.mass hot.mass cold.mass one_ne_zero one_ne_zero
      one_ne_zero).trans (w.count cell ht)
  · intro t ht
    have eq (z) : E z * g t z = w.combine (E z*M z) (E z*P z) (E z*Q z) t := by
      unfold g Mixture.combine
      ring
    simp_rw [eq]
    exact (combine_integral w t init.energy hot.energy cold.energy (by norm_num)
      (by norm_num) (by norm_num)).trans (w.energy cell ht)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Retain
