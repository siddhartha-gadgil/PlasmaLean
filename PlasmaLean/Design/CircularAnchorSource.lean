/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPositiveSource

/-! # Small positive jumps force critical anchors into every positive source -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Fields Forms Contract
open scoped RealInnerProductSpace


variable {A : ℝ × ℝ → ℝ × ℝ →L[ℝ] Space} {F G : ℝ × ℝ → ℝ}
variable {c C D r ε : ℝ} {q : ℝ × ℝ}

variable {m l : ℝ} {S : Set (ℝ × ℝ)}


variable {p : Poly} {R z : ℝ → ℝ → ℝ} {ι : ℝ}

theorem IrrationalTorus.anchor_source (h : IrrationalTorus p R z ι) (hh : IsHarmonic p)
    {g : ℝ × ℝ → ℝ} (cg : ContDiff ℝ 5 g)
    (gx : ∀ x u, g (x+2*π,u) = g (x,u)) (gt : ∀ x u, g (x,u+2*π) = g (x,u))
    (nn : ∀ y, 0 ≤ g y) (pos : 0 < g q) :
    let K := torusMap R z
    let B := target p ∘ K
    ∀ᶠ t : ℝ in 𝓝[>] 0, let A := pressureMetric K B t
      ∃ y, CriticalAnchor A (criticalPeriod A) y ∧ 0 < g y := by
  intro K B
  have emb := h.2.2.2.2.1
  have seed := h.seed_form hh
  obtain ⟨X,l,pl,x,e⟩ := h.positive_trace cg gx gt nn pos
  obtain ⟨Y,a,pa,y,d⟩ := h.positive_trace (q := q) (g := fun _ => 1) contDiff_const
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => zero_le_one) one_pos
  obtain ⟨M,pm,b⟩ := periodic_bound x.1.continuous x.2.1 x.2.2.1
  let k := (a+1)/l
  have pk : 0 < k := by unfold k; positivity
  have kl : k*l = a+1 := div_mul_cancel₀ _ pl.ne'
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < 1/(k^2*M))] with t ht
  intro A
  obtain ⟨tp,ts⟩ := ht
  obtain ⟨ca,px,pt,_⟩ := pressureMetric_regular emb seed tp.le
  have best := (seed.critical emb tp.le).1
  have upper : criticalPeriod A ≤ 4*π+t*a := by
    refine Allowed.compare best.1 ca (seed.add (y.smul t)) (by positivity)
      (fun _ => by positivity) ?_
    intro u
    rw [norm_add_sq_real,real_inner_smul_right,real_inner_comm,Function.comp_apply,d,mul_one]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have larger : criticalPeriod A < 4*π+(t*k)*l := by
    rw [mul_assoc,kl]
    linarith
  let S := {u | 1 ≤ 2*k*g u}
  have bd (u) (out : u ∉ S) :
      ‖B u + (t*k) • X u‖^2 ≤ ‖B u‖^2+2*t := by
    have small : 2*k*g u < 1 := lt_of_not_ge out
    have l₁ := mul_le_mul_of_nonneg_left (b u) (sq_nonneg (t*k))
    have l₂ := mul_lt_mul_of_pos_left ((lt_div_iff₀ (by positivity)).mp ts) tp
    rw [norm_add_sq_real,real_inner_smul_right,real_inner_comm,show ⟪X u,B u⟫ = g u from e u,norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ t*k),mul_pow]
    linarith [mul_lt_mul_of_pos_left small tp]
  obtain ⟨u,hu,an⟩ := (seed.add (x.smul (t*k))).anchor_test px pt best rfl
    (show IsClosed S from isClosed_le continuous_const (continuous_const.mul cg.continuous))
    (fun _ _ => by simp [S,gx]) (fun _ _ => by simp [S,gt]) bd larger
  exact ⟨u,an,pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hu) (by positivity : 0 ≤ 2*k)⟩

end PlasmaLean.Circular.Construction.Flow
