/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphTransversePeak

/-! # Weighted tangential averages of retarded fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Cone
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

theorem Box.col_vanish (a : Box) {s z : ℝ} (h : a.column s z ≤ 0) :
    ∀ᵐ x, a.val s z x = 0 := by
  have eq := le_antisymm h (a.col_pos s z)
  have k := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun x => mul_nonneg (show 0 ≤ beta x from (exp_pos _).le)
      (a.nonneg s z x)) (a.integ s z)).mp eq
  filter_upwards [k] with x hx
  exact (mul_eq_zero.mp hx).resolve_left (exp_pos _).ne'

theorem Box.mass_vanish (d : Box) {s : ℝ} (i : Integrable (d.column s)) (h : d.mass s = 0) :
    ∀ᵐ z, ∀ᵐ x, d.val s z x = 0 := by
  have k := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (d.col_pos s)) i).mp h
  filter_upwards [k] with z hz
  exact d.col_vanish (le_of_eq hz)

namespace Reduction
variable {T K L : ℝ} {a d h : Box} {e : ℕ → Box} {A b : ℝ → ℝ}
    (r : Reduction T K L a d h e A b)
include r

theorem comparison : Comparison T K A d.mass b (fun n => (e n).mass) := by
  refine ⟨r.time,r.length,r.big,r.ib,r.ia,r.ig,r.idm,r.ie,r.positive,?_,?_,?_⟩
  · exact r.ordinary.mono fun s m => ⟨integral_nonneg (d.col_pos s),m⟩
  · exact fun n => (r.singular n).mono fun s m => ⟨integral_nonneg ((e n).col_pos s),m⟩
  intro n
  filter_upwards [ae_restrict_mem measurableSet_Icc,r.profile,r.field] with t ht p f
  exact p.2.2.2.2 _ (f.mono fun z hz => r.column_at ht n z hz)

/-- Vanishing before taking the weighted averages. No pointwise traces
of the kinetic solution along individual rays enter this conclusion. -/
theorem vanish :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ z, ∀ᵐ x,
      a.val t z x = 0 ∧ d.val t z x = 0 ∧ h.val t z x = 0 ∧ ∀ n, (e n).val t z x = 0 := by
  filter_upwards [r.comparison.vanish,r.profile,ae_all_iff.mpr r.cut] with t v p cut
  have ep (n) := (e n).mass_vanish (cut n).1 (v.2.2 n)
  have es : ∀ᵐ z, ∀ n, ∀ᵐ x, (e n).val t z x = 0 := ae_all_iff.mpr ep
  have c := ae_all_iff.mpr (fun n => (cut n).2)
  filter_upwards [p.2.2.2.1,d.mass_vanish p.2.1 v.2.1,es,c] with z az dz ez cz
  filter_upwards [a.col_vanish (az.trans_eq v.1),dz,ae_all_iff.mpr ez,ae_all_iff.mpr cz]
    with x ax dx ex cx
  refine ⟨ax,dx,le_antisymm ?_ (h.nonneg _ _ _),ex⟩
  have lim : Tendsto cutoff atTop (𝓝 0) := by
    unfold cutoff
    simpa only [inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (2:ℝ)⁻¹ by norm_num) (by norm_num)
  have a' : Tendsto (fun n => L*cutoff n) atTop (𝓝 0) := by simpa using lim.const_mul L
  exact ge_of_tendsto' a' fun n => by simpa only [ex n,mul_zero,zero_add] using (cx n)
end Reduction

/-- From the two estimates (M24), the momentum cutoff inequality and
the spherical retarded bound (M25) to equality a.e. The hypotheses on
time slices are all a.e.; there is no extra hypothesis on angular concentration. -/
theorem spherical {T L : ℝ} (a d h : Box) (e : ℕ → Box) {b : ℝ → ℝ}
    (time : 0 ≤ T) (base : 1 ≤ L) (weight : (∫ x, beta x) ≤ L)
    (box : (∫ x, beta x)*d.bound ≤ L)
    (wa : a.Wedge T) (wd : d.Wedge T) (wh : h.Wedge T) (we : ∀ n, (e n).Wedge T)
    (ib : IntegrableOn b (Icc 0 T)) (positive : ∀ᵐ s ∂volume.restrict (Icc 0 T), 1 ≤ b s)
    (ordinary : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      d.mass s ≤ L*accum (fun x => b x*a.peak x) s)
    (singular : ∀ n, ∀ᵐ s ∂volume.restrict (Icc 0 T),
      (e n).mass s ≤ L*scale n*accum (fun x => b x*a.peak x) s)
    (cut : ∀ n, ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ᵐ z : ℝ, ∀ᵐ x,
      h.val s z x ≤ L*(e n).val s z x + L*cutoff n)
    (field : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ z : ℝ, ∀ᵐ x,
      a.val t z x ≤ L * retarded (packet d a h t) t z x) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ z, ∀ᵐ x,
      a.val t z x = 0 ∧ d.val t z x = 0 ∧ h.val t z x = 0 ∧ ∀ n, (e n).val t z x = 0 := by
  let K := max T (max L (L*exp T*(2*L^2)))
  have k : L ≤ K := le_max_of_le_right (le_max_left _ _)
  have p : ∀ᵐ s ∂volume.restrict (Icc 0 T), 0 ≤ accum (fun x => b x*a.peak x) s := by
    have m := accum_mono (a.weighted_peak ib)
      (positive.mono fun s hs => mul_nonneg (zero_le_one.trans hs) (a.peak_nonneg s))
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simpa [accum] using m (left_mem_Icc.mpr time) hs hs.1
  apply Reduction.vanish (K := K) (A := a.peak) (b := b) (L := L)
  refine ⟨time,le_max_left _ _,base.trans k,base,le_max_of_le_right (le_max_right _ _),
    weight,box,ib,a.peak_integrable T,a.weighted_peak ib,d.mass_integrable wd,
    fun n => (e n).mass_integrable (we n),positive.mono fun s m => ⟨m,a.peak_nonneg s⟩,
    ?_,?_,?_,?_,field⟩
  · filter_upwards [ordinary,p] with s ds ps
    exact ds.trans (mul_le_mul_of_nonneg_right k ps)
  · intro n
    filter_upwards [singular n,p] with s ds ps
    exact ds.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k (scale_pos n).le) ps)
  · filter_upwards [a.wedge_bound wa,d.wedge_bound wd,h.wedge_bound wh] with s u v w
    exact ⟨u.1,v.1,w.1,a.peak_upper s,a.peak_min s⟩
  intro n
  filter_upwards [(e n).wedge_bound (we n),cut n] with s m c
  exact ⟨m.1,c⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Cone
