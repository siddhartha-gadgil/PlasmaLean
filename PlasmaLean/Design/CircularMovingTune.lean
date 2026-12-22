/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingAuto

/-! # Uniform schedules and quadratic bounds for moving comparisons -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Real

private theorem fixed_schedule {s σ A D r : ℝ} (ps : 0 < σ) (hu : σ ≤ 1)
    (room : 8*σ < s) (pa : 0 < A) (pd : 0 < D) (pr : 0 < r) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, ∃ run : Schedule s σ e A D r,
      run.loss 0 = σ ∧ run.budget.tailFactor = 2*(D/σ^12)*(2^24)*(A/σ^24) := by
  let a := A/σ^24
  let d := D/σ^12
  let b := (2:ℝ)^24
  have ha : 0 < a := by unfold a; positivity
  have hd : 0 < d := by unfold d; positivity
  have hb : 1 ≤ b := one_le_pow₀ (by norm_num)
  have tiny (x y : ℝ) (hy : 0 < y) : ∀ᶠ e : ℝ in 𝓝[>] 0, x*e < y :=
    ((continuous_const.mul continuous_id).continuousAt.eventually
      (gt_mem_nhds (show x * (0 : ℝ) < y by simpa using hy))).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,tiny (a*b) (1/2) (by norm_num),
    tiny (2*d) (1/2) (by norm_num),tiny (2*d) (r/2) (half_pos pr)] with e he hab hde hdr
  have pe : 0 < e := he
  let E : ℕ → ℝ := Nat.rec e (fun n x => a * b^n * x^2)
  have nn (n : ℕ) : 0 ≤ E n := by
    cases n with
    | zero => exact pe.le
    | succ n =>
      change 0 ≤ a * b^n * (E n)^2
      positivity
  let q : Budget := ⟨a,b,d,E,ha,hb,hd.le,nn,fun _ => le_rfl,hab.le,hde.le⟩
  let w := fun n : ℕ => σ / 2^n
  have pos (n : ℕ) : 0 < w n := by unfold w; positivity
  refine ⟨⟨fun n => s - 4*σ + 4*w n,w,q,?_,rfl,pos,?_,?_,?_,?_,?_,?_,?_⟩,by simp [w],rfl⟩
  · simp [w]
  · intro n
    exact div_le_one_of_le₀ (hu.trans (one_le_pow₀ (by norm_num))) (by positivity)
  · intro n
    linarith [pos n]
  · intro n
    unfold w
    rw [pow_succ]
    ring
  · intro n
    linarith [pos n]
  · intro n
    change A*(E n)^2/(σ / 2^n)^24 ≤ A/σ^24 * ((2:ℝ)^24)^n * (E n)^2
    rw [div_pow, ← pow_mul, Nat.mul_comm n 24, pow_mul]
    exact le_of_eq (by field_simp)
  · intro n
    change D*E n/(σ / 2^n)^12 ≤ D/σ^12 * (((2:ℝ)^24)^n * E n)
    rw [div_pow, ← pow_mul, Nat.mul_comm n 12, pow_mul]
    calc
      _ = D/σ^12 * (((2:ℝ)^12)^n * E n) := by field_simp
      _ ≤ _ := by
        have := nn n
        gcongr <;> norm_num
  · have h := (newton_decay q.ha q.hb q.hn q.step q.small).2.2
    unfold Budget.cost
    rw [tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left h q.hd).trans ?_
    change d * (2*e) ≤ r/2
    linarith


def MovingCosts {q : Plan} {ω : ℝ} (w : Allowed q ω) (D C m A B J Q : ℝ) : Prop :=
  81*A*D^2 ≤ q.e ∧ 81*B*D^2+6*D ≤ q.e ∧
  q.run.budget.tailFactor*q.e^2 +
    Setup.firstCost (w.atStep 0) (81*A) (81*B) (81*J) 6 Q * D^2 ≤ C*D^2 ∧
  2*((w.atStep 0).slope (81*A+81*A) * D^2 + 2*q.run.budget.tailFactor*q.e^2) ≤ C*D^2 ∧
  81*B ≤ m*(C/3)


theorem Settings.moving_rates (d : Settings) (a : ℝ) :
    ∃ σ U V : ℝ, 0 < σ ∧ 0 < U ∧ 0 < V ∧
      ∀ᶠ e : ℝ in 𝓝[>] 0, ∃ run : Schedule d.s σ e U V d.r,
        run.loss 0 = σ ∧ run.budget.tailFactor = 2*(V/σ^12)*(2^24)*(U/σ^24) ∧
        ∀ ω ∈ threeWindow d.γ 1 a, Allowed (d.plan run) ω := by
  have l := d.hL
  have b := d.hB
  have r := d.hr
  let K := Scale.C d.γ d.M d.m
  have pk : 0 < K := by
    have := d.hp
    have := d.hm
    have := d.hM
    unfold K Scale.C Scale.C₂ Scale.Cβ Scale.Cr Scale.C₁
    positivity
  let U := 3*d.L^2 + 2*d.L + 2 + (|a|+1)
  have pu : 0 < U := by unfold U; positivity
  let A := 2*(3*K + 16*d.B*(U*K/d.r)^2)
  let D := 2*U*K
  obtain ⟨σ,hσ,lt⟩ := exists_between (lt_min zero_lt_one (div_pos d.ps (by norm_num : (0:ℝ) < 8)))
  have sched := fixed_schedule hσ (lt_min_iff.mp lt).1.le
    (show 8*σ < d.s by linarith [(lt_min_iff.mp lt).2])
    (show 0 < A by unfold A; positivity) (show 0 < D by unfold D; positivity) d.hr
  refine ⟨σ,A,D,hσ,by unfold A; positivity,by unfold D; positivity,?_⟩
  filter_upwards [sched] with e ok
  obtain ⟨run,loss,tail⟩ := ok
  refine ⟨run,loss,tail,?_⟩
  rintro ω ⟨mem,m⟩
  have ⟨lower,upper⟩ := abs_le.mp (show |ω-a| ≤ 1 from m)
  have abs_le : |ω| ≤ |a|+1 := by
    apply abs_le.mpr
    constructor <;> linarith [le_abs_self a,neg_le_abs a]
  refine ⟨mem,?_,?_⟩
  · change 2*(3*K + 16*d.B*((3*d.L^2 + 2*d.L + 2 + |ω|)*K/d.r)^2) ≤ A
    unfold A U
    gcongr
  · change 2*(3*d.L^2 + 2*d.L + 2 + |ω|)*K ≤ D
    unfold D U
    gcongr


theorem Settings.tune_moving (d : Settings) (a A B J R : ℝ) {m : ℝ} (pm : 0 < m) (pj : 0 ≤ J) :
    ∃ σ U V C : ℝ, 0 < σ ∧ 0 < U ∧ 0 < V ∧ 0 < C ∧
      ∀ᶠ D : ℝ in 𝓝[>] 0, ∃ run : Schedule d.s σ (7*D) U V d.r,
        ∀ ω ∈ threeWindow d.γ 1 a, ∃ w : Allowed (d.plan run) ω,
          ∀ Q : ℝ, 1/Q ≤ R → MovingCosts w D C m A B J Q := by
  obtain ⟨σ,U,V,ps,pu,pv,sched⟩ := d.moving_rates a
  let T := 2*(V/σ^12)*(2^24)*(U/σ^24)
  let H := 884736*((81*A+81*A)/d.γ)/σ^6
  let F := (81*B+d.M*H+6*(81*J)*R)/d.m
  let C := max 1 (max (49*T+F) (max (2*(H+98*T)) (243*B/m)))
  have c : 1 ≤ C := le_max_left _ _
  have ⟨c₁,c₂,c₃⟩ : 49*T+F ≤ C ∧ 2*(H+98*T) ≤ C ∧ 243*B/m ≤ C := by
    rw [← max_le_iff,← max_le_iff]
    exact le_max_right _ _
  refine ⟨σ,U,V,C,ps,pu,pv,zero_lt_one.trans_le c,?_⟩
  have tend : Tendsto (fun D : ℝ => 7*D) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have id0 : Tendsto (fun D : ℝ => D) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
        tendsto_id
      simpa using (tendsto_const_nhds (x := (7:ℝ))).mul id0
    · filter_upwards [self_mem_nhdsWithin] with D (p : 0 < D)
      exact mul_pos (by norm_num) p
  have tiny (x : ℝ) : ∀ᶠ D : ℝ in 𝓝[>] 0, 81*x*D < 1 :=
    ((continuous_const.mul continuous_id).continuousAt.eventually
      (gt_mem_nhds (show 81*x*(0:ℝ) < 1 by simp))).filter_mono nhdsWithin_le_nhds
  filter_upwards [tend.eventually sched,tiny A,tiny B,self_mem_nhdsWithin]
    with D ok ea eb (pd : 0 < D)
  obtain ⟨run,loss,tail,allowed⟩ := ok
  refine ⟨run,fun ω hω => ⟨allowed ω hω,?_⟩⟩
  intro Q hQ
  let w := allowed ω hω
  have hs : (w.atStep 0).slope (81*A+81*A) = H := by
    change 884736*((81*A+81*A)/d.γ)/(run.loss 0)^6 = H
    rw [loss]
  have hf : Setup.firstCost (w.atStep 0) (81*A) (81*B) (81*J) 6 Q ≤ F := by
    unfold Setup.firstCost
    rw [hs]
    apply div_le_div_of_nonneg_right _ d.hm.le
    apply add_le_add_right
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hQ (by positivity)
  refine ⟨?_,?_,?_,?_,?_⟩
  · change 81*A*D^2 ≤ 7*D
    linarith [mul_lt_mul_of_pos_right ea pd]
  · change 81*B*D^2+6*D ≤ 7*D
    linarith [mul_lt_mul_of_pos_right eb pd]
  · change run.budget.tailFactor*(7*D)^2 + Setup.firstCost (w.atStep 0) _ _ _ _ _ * D^2 ≤ _
    rw [tail]
    linarith [mul_le_mul_of_nonneg_right (add_le_add (le_refl (49*T)) hf |>.trans c₁) (sq_nonneg D)]
  · change 2*((w.atStep 0).slope _ * D^2 + 2*run.budget.tailFactor*(7*D)^2) ≤ _
    rw [tail,hs]
    linarith [mul_le_mul_of_nonneg_right c₂ (sq_nonneg D)]
  · linarith [(div_le_iff₀ pm).mp c₃]


theorem MovingCosts.quadratic {t m M β : ℝ} {S T : MetricSheet t m M β}
    {q : Plan} {D C r R ω x y A B J Q : ℝ} {w : Allowed q ω}
    (cost : MovingCosts w D C m A B J Q)
    (d : S.Comparison T q x y D A B J Q) (pq : 0 < Q) (lo : r ≤ 1/Q) (hi : 1/Q ≤ R)
    (tube : d.pair.setup.Tube ω) (ms : S.g.ShiftMargin t q.r S.r S.F)
    (mt : T.g.ShiftMargin t q.r T.r T.F) : S.QuadraticPair T D C r R ω x y := by
  obtain ⟨he,hv,c,u,v⟩ := cost
  exact ⟨q,A,B,J,Q,d,w,pq,lo,hi,he,hv,c,u,v,tube,ms,mt⟩

end PlasmaLean.Circular.CoilControl.Newton
