/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPressureR3Regular

/-! # Control of both periods, the potential, and all first derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
open Set Filter Topology Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton

theorem restrict_smooth {g : Labels} {s u : ℝ} (c : g.Smooth s) (l : u ≤ s) : g.Smooth u :=
  ⟨fun _ h => c.x _ (smaller l h),fun _ h => c.w _ (smaller l h),
   c.xa,c.xu,c.wa,c.wu⟩

private theorem first_bound (p : Scale) : p.value p.first ≤ size p := by
  have s := p.hs
  have a : 0 ≤ p.first / p.γ := div_nonneg p.first_nn p.hp.le
  have b : p.value p.first ≤ p.slope p.first := by
    unfold Scale.value Scale.slope
    refine (div_le_div_of_nonneg_left (by positivity)
      (pow_pos s 6) (pow_le_pow_of_le_one s.le p.hu (show 5 ≤ 6 by norm_num))).trans ?_
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  exact b.trans (p.slope_first_le.trans (p.to_size (by norm_num)))

theorem Change.mono {g h : Labels} {s r b B : ℝ} (a : Change s g h b)
    (l : r ≤ s) (e : b ≤ B) : Change r g h B :=
  ⟨a.first.trans e,a.second.trans e,fun _ hz => (a.state _ (smaller l hz)).trans e,
   fun _ hz => (a.potential _ (smaller l hz)).trans e⟩

theorem Change.add {g h k : Labels} {s b B : ℝ} (a : Change s g h b)
    (d : Change s h k B) : Change s g k (b+B) :=
  ⟨(dist_triangle _ h.b _).trans (add_le_add a.first d.first),
   (dist_triangle _ h.c _).trans (add_le_add a.second d.second),
   fun z hz => (dist_triangle _ (h.state z) _).trans
     (add_le_add (a.state _ hz) (d.state _ hz)),
   fun z hz => (dist_triangle _ (wp h z) _).trans
     (add_le_add (a.potential _ hz) (d.potential _ hz))⟩

namespace Test
variable (a : Test) {H : Hamiltonian} {g : Labels}

theorem smooth (c : Controlled H g a.s a.ρ a.K) (b : Errors H a.ω g a.s a.e) :
    (correct H a.ω g).Smooth (a.s-4*a.δ) := by
  have r := a.regular c b
  have u := Labels.Smooth.advance (p := a.scale) (g := g) c.smooth r
  exact restrict_smooth u (show a.s-4*a.δ ≤ a.s-a.δ-a.δ by linarith [a.pos])

set_option maxHeartbeats 650000 in
theorem changes (c : Controlled H g a.s a.ρ a.K) (b : Errors H a.ω g a.s a.e) :
    Change (a.s-4*a.δ) (correct H a.ω g) g
      (amp a.scale (a.K*a.K) * size a.scale) := by
  have reg := a.regular c b
  have pos := a.scale.he.trans a.scale.e_le_size
  have more : 1+|a.scale.ω| ≤ amp a.scale (a.K*a.K) := by
    unfold amp
    linarith [sq_nonneg (a.K*a.K),mul_self_nonneg a.K]
  have beta := reg.valid.beta.trans (a.scale.beta_le.trans (a.scale.to_size (by norm_num)))
  refine ⟨?_,?_,?_,?_⟩
  · change dist (g.b+(terms H g a.ω).beta a.ω) g.b ≤ _
    rw [dist_eq_norm,add_sub_cancel_left]
    exact beta.trans (le_mul_of_one_le_left pos
      ((le_add_of_nonneg_right (abs_nonneg _)).trans more))
  · change dist (g.c+(terms H g a.ω).kappa a.ω) g.c ≤ _
    rw [dist_eq_norm,add_sub_cancel_left]
    refine reg.valid.kappa.trans (le_trans ?_ (mul_le_mul_of_nonneg_right more pos))
    rw [add_mul,one_mul]
    exact add_le_add a.scale.e_le_size (mul_le_mul_of_nonneg_left
      (a.scale.beta_le.trans (a.scale.to_size (by norm_num))) (abs_nonneg _))
  · intro z hz
    have h := a.outer hz
    have base := g.base a.ω (slice H) (slice (part H)) (c.nz a.one h)
    have eq : (correct H a.ω g).state z = (jets H g a.ω z).base +
        (jets H g a.ω z).delta ((terms H g a.ω).step a.ω z) :=
      reg.read_update (a.inner hz) ((c.smooth.x z h).differentiableAt (by norm_num))
        ((c.smooth.w z h).differentiableAt (by norm_num)) base
    change g.state z = (jets H g a.ω z).base at base
    rw [eq,base,dist_eq_norm,add_sub_cancel_left]
    exact reg.displacement (a.inner hz)
  · intro z hz
    let f := terms H g a.ω
    let j := jets H g a.ω z
    have eq : wp (correct H a.ω g) z - wp g z =
        j.P*j.J*f.xi a.ω z + f.v a.ω z := by
      simp only [wp,correct,Labels.advance,updateW,j,f]
      ring
    have h := a.outer hz
    have x := (step_bound reg.valid (a.inner hz)).1
    have u := ((reg.J.bound _ h))
    have v := (reg.valid.energy.1.bound z
      (smaller (sub_le_self _ a.scale.hs.le) (a.inner hz))).trans (first_bound a.scale)
    have y := (norm_mul_le j.P j.J).trans
      (mul_le_mul (reg.P.bound _ h) u (norm_nonneg _) (mul_self_nonneg _))
    rw [dist_eq_norm,eq]
    refine (norm_add_le _ _).trans ((add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul y x (norm_nonneg _) (mul_self_nonneg _))) v).trans ?_)
    rw [← add_one_mul]
    apply mul_le_mul_of_nonneg_right _ pos
    unfold amp
    nlinarith [mul_self_nonneg a.K,abs_nonneg a.scale.ω]

end Test

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
