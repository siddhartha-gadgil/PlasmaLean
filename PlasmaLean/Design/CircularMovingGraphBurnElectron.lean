/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnEvolution

/-! # Nonnegative electron mixture in the normalized burn cell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Burn

open MeasureTheory Set Bath.Burn

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {q S : ℝ} {k : X × Y → ℝ} {u : ℝ → X → ℝ} {v : ℝ → Y → ℝ}
  {K : X → ℝ} {J : Y → ℝ} {H : X × Y → ℝ} {x : ℝ → State}

namespace Electron

def loss (s : State) :=
  (s.D+s.H)/(s.e*(40-s.u)) + (s.B+s.C)/(s.e*(s.u-10)) + 2*s.ash/s.e

private theorem affine (s : State) (w h c : ℝ) :
    s.source w h c = s.source 0 h c - loss s * w := by
  unfold State.source loss
  ring

private theorem controller (cell : Cell μ ν q S k u v K J H x) (hot cold : ℝ) :
    ContinuousOn (fun t => loss (x t)) (Icc 0 S) ∧
    ContinuousOn (fun t => (x t).source 0 hot cold) (Icc 0 S) := by
  have b := cell.source.pulse.bounds
  have ce : ContinuousOn (fun t => (x t).e) (Icc 0 S) :=
    fun t ht => ((cell.rates t ht).exhaust (b t ht)).1.continuousAt.continuousWithinAt
  have cw : ContinuousOn (fun t => (x t).WE) (Icc 0 S) :=
    fun t ht => ((cell.rates t ht).exhaust (b t ht)).2.continuousAt.continuousWithinAt
  have cf : ContinuousOn (fun t => (x t).fast) (Icc 0 S) :=
    fun t ht => (cell.rates t ht).fast.continuousAt.continuousWithinAt
  have cs : ContinuousOn (fun t => (x t).WF) (Icc 0 S) :=
    fun t ht => (cell.rates t ht).stock.continuousAt.continuousWithinAt
  have ca : ContinuousOn (fun t => (x t).ash) (Icc 0 S) :=
    fun t ht => (cell.rates t ht).ash.continuousAt.continuousWithinAt
  have cy : ContinuousOn (fun t => (x t).Y) (Icc 0 S) :=
    (cell.d.continuous_spent cell.daughter (B := 3900) fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(cell.birth z).1] : 0 ≤ H z)]
      exact (cell.birth z).2).congr cell.alpha
  have cl : ContinuousOn (fun t => (x t).L) (Icc 0 S) :=
    (cell.d.continuous_spent (B := 400)
      ((cell.first.measurable.comp measurable_fst).add (cell.second.measurable.comp measurable_snd))
      fun z => (norm_add_le _ _).trans
        (by simp only [Function.comp_apply]; linarith [cell.first.bound z.1,cell.second.bound z.2])).congr cell.energy
  have ne (t) (ht : t ∈ Icc 0 S) : (x t).e ≠ 0 := by linarith [(b t ht).numbers.2.1]
  have cu : ContinuousOn (fun t => (x t).u) (Icc 0 S) := cw.div ce ne
  have cd : ContinuousOn (fun t => (x t).D) (Icc 0 S) := by
    unfold State.D State.J
    fun_prop
  have cg : ContinuousOn (fun t => (x t).G) (Icc 0 S) := by
    unfold State.G State.J
    fun_prop
  have ch : ContinuousOn (fun t => (x t).H) (Icc 0 S) := by
    unfold State.H
    fun_prop
  have cz : ContinuousOn (fun t => (x t).Z) (Icc 0 S) := by
    unfold State.Z
    fun_prop
  have p : ContinuousOn (fun t => ((x t).D+(x t).H)/((x t).e*(40-(x t).u))) (Icc 0 S) :=
    (cd.add ch).div (ce.mul (continuousOn_const.sub cu))
      (fun t ht => mul_ne_zero (ne t ht) (by linarith [(b t ht).temp.2.1]))
  have m : ContinuousOn (fun t => (x t).B+(x t).C) (Icc 0 S) := by
    apply ((((cy.sub cl).add ch).sub cz).sub cg).congr
    intro t _
    simp only [Pi.add_apply, Pi.sub_apply]
    unfold State.C
    ring
  have r := m.div (ce.mul (cu.sub (continuousOn_const (c := (10:ℝ)))))
    (fun t ht => mul_ne_zero (ne t ht) (by simp only [Pi.sub_apply]; linarith [(b t ht).temp.1]))
  have l := (continuousOn_const (c := (2:ℝ)) |>.mul ca).div ce ne
  refine ⟨(p.add r).add l, ?_⟩
  exact ((p.mul ((ce.mul continuousOn_const).sub continuousOn_const)).add
    (r.mul ((ce.mul continuousOn_const).sub continuousOn_const))).sub (l.mul continuousOn_const)

/-- One nonnegative coefficient in the electron relaxation law. -/
structure Weight (x : ℝ → State) (S initial hot cold : ℝ) (w : ℝ → ℝ) : Prop where
  start : w 0 = initial
  pos : ∀ t ∈ Icc 0 S, 0 ≤ w t
  rate : ∀ t ∈ Icc 0 S, HasDerivAt w ((x t).source (w t) hot cold) t

theorem weight_exists (cell : Cell μ ν q S k u v K J H x)
    {a h c : ℝ} (pa : 0 ≤ a) (ph : 0 ≤ h) (pc : 0 ≤ c) :
    ∃ w, Weight x S a h c w := by
  obtain ⟨l,m⟩ := controller cell h c
  let g := fun t : ℝ => min S (max 0 t)
  have cg : Continuous g := by unfold g; fun_prop
  have gi (t) : g t ∈ Icc 0 S :=
    ⟨le_min cell.d.duration.1 (le_max_left _ _), min_le_left _ _⟩
  let L := fun t => loss (x (g t))
  let F := fun t => (x (g t)).source 0 h c
  have cl : Continuous L := l.comp_continuous cg gi
  have cf : Continuous F := m.comp_continuous cg gi
  have pf (t) : 0 ≤ F t := by
    have b := cell.source.pulse.bounds _ (gi t)
    have pe : 0 ≤ (x (g t)).e := by linarith [b.numbers.2.1]
    simp only [F, State.source, sub_zero, mul_zero]
    exact add_nonneg (mul_nonneg b.positive.1 (mul_nonneg pe ph))
      (mul_nonneg b.positive.2.1 (mul_nonneg pe pc))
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
  have gt : g t = t := min_eq_right_iff.mpr (max_le cell.d.duration.1 ht.2) |>.trans
    (max_eq_right ht.1)
  simp only [Pi.neg_apply, w, B, F, L, gt]
  rw [← mul_assoc (Real.exp (-A t)) (Real.exp (A t)), ← Real.exp_add, neg_add_cancel,
    Real.exp_zero]
  ring

private theorem unique {f g : ℝ → ℝ} {h c : ℝ} (b : ∀ t ∈ Icc 0 S, (x t).Bounds)
    (init : f 0 = g 0)
    (df : ∀ t ∈ Icc 0 S, HasDerivAt f ((x t).source (f t) h c) t)
    (dg : ∀ t ∈ Icc 0 S, HasDerivAt g ((x t).source (g t) h c) t)
    {t : ℝ} (ht : t ∈ Icc 0 S) : f t = g t := by
  let r := fun s => (f s - g s)^2
  have dr (s) (hs : s ∈ Icc 0 S) : HasDerivAt r (-2 * loss (x s) * r s) s := by
    convert ((df s hs).sub (dg s hs)).pow 2 using 1
    rw [affine, affine (x s) (g s)]
    simp only [r, Pi.sub_apply]
    ring
  have m : AntitoneOn r (Icc 0 S) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
    · exact fun s hs => (dr s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (dr s (interior_subset hs)).differentiableAt.differentiableWithinAt
    intro s hs
    have h' := (b s (interior_subset hs)).positive
    rw [(dr s (interior_subset hs)).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (add_nonneg (add_nonneg h'.1 h'.2.1) h'.2.2)) (sq_nonneg _)
  have z := m (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  simp only [r, init, sub_self, zero_pow (by norm_num : 2 ≠ 0)] at z
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm z (sq_nonneg _)))

/-- Mixture coefficients in order of initial, heating and cooling profiles. -/
structure Mixture (x : ℝ → State) (S : ℝ) where
  a : ℝ → ℝ
  b : ℝ → ℝ
  c : ℝ → ℝ
  first : Weight x S 1 0 0 a
  hot : Weight x S 0 1 0 b
  cold : Weight x S 0 0 1 c

namespace Mixture
variable (w : Mixture x S)

/-- The mixture applied to three observables. -/
def combine (u v r t : ℝ) := w.a t*u + w.b t*v + w.c t*r

theorem initial (u v r : ℝ) : w.combine u v r 0 = u := by
  simp [combine, w.first.start, w.hot.start, w.cold.start]

theorem rate (u v r : ℝ) (t) (ht : t ∈ Icc 0 S) :
    HasDerivAt (w.combine u v r) ((x t).source (w.combine u v r t) v r) t := by
  convert (((w.first.rate t ht).mul_const u).add ((w.hot.rate t ht).mul_const v)).add
    ((w.cold.rate t ht).mul_const r) using 1
  · rfl
  unfold State.source combine
  ring

theorem count (cell : Cell μ ν q S k u v K J H x)
    {t} (ht : t ∈ Icc 0 S) : w.combine 1 1 1 t = (x t).e := by
  refine unique (g := fun r => (x r).e) cell.source.pulse.bounds ?_ (w.rate 1 1 1)
    (fun r hr => ((cell.rates r hr).exhaust (cell.source.pulse.bounds r hr)).1) ht
  simp [initial, State.e, cell.initial.1,cell.initial.2.1,cell.empty.1]

theorem energy (cell : Cell μ ν q S k u v K J H x)
    {t} (ht : t ∈ Icc 0 S) : w.combine 22.5 40 10 t = (x t).WE := by
  refine unique (g := fun r => (x r).WE) cell.source.pulse.bounds ?_ (w.rate 22.5 40 10)
    (fun r hr => ((cell.rates r hr).exhaust (cell.source.pulse.bounds r hr)).2) ht
  simp [initial, State.WE, cell.initial.2.2,cell.empty.2,cell.empty.1]

end Mixture

/-- Velocity law normalized to one electron and the specified mean energy. -/
structure Profile {V : Type} [MeasurableSpace V] (ρ : Measure V) (E M : V → ℝ)
    (a : ℝ) : Prop where
  pos : ∀ z, 0 ≤ M z
  mass : (∫ z, M z ∂ρ) = 1
  energy : (∫ z, E z * M z ∂ρ) = a

variable {V : Type} [MeasurableSpace V] {ρ : Measure V} {E M P Q : V → ℝ}

private theorem combine_integral (w : Mixture x S) {a b c : ℝ} (t : ℝ)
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
    (x : ℝ → State) (S : ℝ) (w : Mixture x S) (g : ℝ → V → ℝ) : Prop where
  mixture : ∀ t z, g t z = w.combine (M z) (P z) (Q z) t
  initial : ∀ z, g 0 z = M z
  positive : ∀ t ∈ Icc 0 S, ∀ z, 0 ≤ g t z
  number : ∀ t ∈ Icc 0 S, (∫ z, g t z ∂ρ) = (x t).e
  energy : ∀ t ∈ Icc 0 S, (∫ z, E z * g t z ∂ρ) = (x t).WE
  relaxation : ∀ t ∈ Icc 0 S, ∀ z, HasDerivAt (fun s => g s z)
    ((x t).source (g t z) (P z) (Q z)) t

end Electron

open Electron

/-- Realize the homogeneous electron controller of any constructed cell. -/
theorem Cell.electrons {V : Type} [MeasurableSpace V] {ρ : Measure V} {E M P Q : V → ℝ}
    (cell : Cell μ ν q S k u v K J H x)
    (init : Profile ρ E M 22.5) (hot : Profile ρ E P 40) (cold : Profile ρ E Q 10) :
    ∃ (w : Mixture x S) (g : ℝ → V → ℝ), Realizes ρ E M P Q x S w g := by
  obtain ⟨a,ha⟩ := weight_exists cell zero_le_one le_rfl le_rfl
  obtain ⟨b,hb⟩ := weight_exists cell le_rfl zero_le_one le_rfl
  obtain ⟨c,hc⟩ := weight_exists cell le_rfl le_rfl zero_le_one
  let w : Mixture x S := ⟨a,b,c,ha,hb,hc⟩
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

end PlasmaLean.Circular.Construction.Flow.Persist.Burn
