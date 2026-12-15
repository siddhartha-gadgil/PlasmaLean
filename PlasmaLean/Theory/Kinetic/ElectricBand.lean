/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Kinetic.LabelDrift
public import PlasmaLean.Theory.Fields.ODEContinuation
public import Mathlib.Analysis.ODE.Gronwall

/-!
# Guiding centres in a static electric potential (Q-38, N-220)

Source: "Proofs for PlasmaLean" (15 December 2026), Q-38, pp. 4–6, assessed in N-220.

Static, nonrelativistic, collisionless Littlejohn model with an electrostatic potential `V`:
`G = μ∇|B| + q∇V`, `d = b · B*`,
`d Ẋ = v B* + q⁻¹ b × G`, `m d v̇ = −B* · G` (`ElectricOrbit`). For `V` constant this is the
magnetic model `LittlejohnOrbit` (`ElectricOrbit.toLittlejohn_of_const`).

* `energyE_hasDerivAt`, `kinetic_energy_identity`: `K + qV` is conserved for every static
  voltage, `K = m v²/2 + μ|B|`.
* `flux_rate_eq`: for a flux potential (`∇V = Φ′ ∇ψ` with `B · ∇ψ = 0`) the electric drift is
  tangent to flux surfaces, so `ψ(X)` changes at the magnetic rate `LabelDrift.rate`;
  `velocity_sub_magnetic`: the change of the velocity is `d⁻¹ Φ′ b × ∇ψ`.
* `flux_excursion`: in vacuum, with `|∇ψ| |∇|B|| 2/(|q||B|²) ≤ A` and `Φ` `L`-Lipschitz,
  `|ψ(X t) − ψ(X 0)| ≤ A K(0) (e^{ct} − 1)/c`, `c = A |q| L` (Grönwall).
* `stays_in_of_energy_box`, `exists_global_of_energy_box`: a strict energy barrier on the
  frontier of a phase region `W` with compact closure in the regular set traps every partial
  solution in `W` and gives a global orbit (`fluxBand_of_energy_boxes`, static hypotheses only).
-/

@[expose] public section
noncomputable section

open Set Filter Topology Real
open scoped RealInnerProductSpace

namespace PlasmaLean.Contract.Electric

open Kinetic Kinetic.GCLittlejohn Fields

/-- The generalized force `G = μ ∇|B| + q ∇V`. -/
def forceG (μ q : ℝ) (B : Space → Space) (V : Space → ℝ) (x : Space) : Space :=
  μ • gradAbsB B x + q • gradient V x

theorem cross_smul_right (a : ℝ) (u w : Space) : cross u (a • w) = a • cross u w := by
  simp only [cross, WithLp.ofLp_smul, map_smul, WithLp.toLp_smul]

theorem cross_add_right (u w w' : Space) : cross u (w + w') = cross u w + cross u w' := by
  simp only [cross, WithLp.ofLp_add, map_add, WithLp.toLp_add]

/-- **Electric Littlejohn orbit** (supplied model; static `B`, `E = −∇V`). -/
structure ElectricOrbit (m q μ : ℝ) (B : Space → Space) (V : Space → ℝ) (X : ℝ → Space)
    (v : ℝ → ℝ) : Prop where
  /-- Guiding-centre velocity. -/
  hX : ∀ t, HasDerivAt X ((BstarPar m q B (v t) (X t))⁻¹ •
    (v t • Bstar m q B (v t) (X t) + q⁻¹ • cross (bhat B (X t)) (forceG μ q B V (X t)))) t
  /-- Parallel velocity. -/
  hv : ∀ t, HasDerivAt v (-m⁻¹ * (BstarPar m q B (v t) (X t))⁻¹ *
    ⟪Bstar m q B (v t) (X t), forceG μ q B V (X t)⟫) t

/-- For a constant voltage the electric model is the magnetic Littlejohn model. -/
theorem ElectricOrbit.toLittlejohn_of_const {m q μ c : ℝ} {B : Space → Space}
    {X : ℝ → Space} {v : ℝ → ℝ} (h : ElectricOrbit m q μ B (fun _ => c) X v) :
    LittlejohnOrbit m q μ B X v := by
  have hG : ∀ x, forceG μ q B (fun _ => c) x = μ • gradAbsB B x := by
    intro x; simp [forceG]
  constructor
  · intro t
    have := h.hX t
    simp only [hG] at this
    convert this using 3
    rw [cross_smul_right, smul_smul, div_eq_mul_inv, mul_comm]
  · intro t
    have := h.hv t
    simp only [hG, inner_smul_right] at this
    convert this using 1
    ring

/-- The total energy `m v²/2 + μ|B| + qV`. -/
def energyE (m q μ : ℝ) (B : Space → Space) (V : Space → ℝ) (x : Space) (v : ℝ) : ℝ :=
  m * v ^ 2 / 2 + μ * ‖B x‖ + q * V x

private theorem inner_cross_self₂ (u w : Space) : ⟪w, cross u w⟫ = 0 :=
  Kinetic.inner_cross_self' u w

/-- **Energy identity**: `K + qV` has zero derivative along an electric orbit, for any static
voltage. The cancellation is `d (K̇ + qV̇) = −v B*·G + G·(v B* + q⁻¹ b × G) = 0`. -/
theorem energyE_hasDerivAt {m q μ : ℝ} {B : Space → Space} {V : Space → ℝ} {X : ℝ → Space}
    {v : ℝ → ℝ} (h : ElectricOrbit m q μ B V X v) (hm : m ≠ 0)
    (hB : ∀ t, DifferentiableAt ℝ (fun y => ‖B y‖) (X t))
    (hV : ∀ t, DifferentiableAt ℝ V (X t)) (t : ℝ) :
    HasDerivAt (fun s => energyE m q μ B V (X s) (v s)) 0 t := by
  set Xd := (BstarPar m q B (v t) (X t))⁻¹ •
    (v t • Bstar m q B (v t) (X t) + q⁻¹ • cross (bhat B (X t)) (forceG μ q B V (X t)))
  have hn : HasDerivAt (fun s => ‖B (X s)‖) ⟪gradAbsB B (X t), Xd⟫ t :=
    ((hB t).hasGradientAt.hasFDerivAt).comp_hasDerivAt t (h.hX t)
  have hVd : HasDerivAt (fun s => V (X s)) ⟪gradient V (X t), Xd⟫ t :=
    ((hV t).hasGradientAt.hasFDerivAt).comp_hasDerivAt t (h.hX t)
  have hH := ((((h.hv t).pow 2).const_mul m |>.div_const 2).add (hn.const_mul μ)).add
    (hVd.const_mul q)
  convert hH using 1
  · funext s; simp [energyE]
  have key : μ * ⟪gradAbsB B (X t), Xd⟫ + q * ⟪gradient V (X t), Xd⟫ =
      ⟪forceG μ q B V (X t), Xd⟫ := by
    simp only [forceG, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  have hc : ⟪forceG μ q B V (X t), Xd⟫ = (BstarPar m q B (v t) (X t))⁻¹ *
      (v t * ⟪Bstar m q B (v t) (X t), forceG μ q B V (X t)⟫) := by
    simp only [Xd, inner_smul_right, inner_add_right, inner_cross_self₂, mul_zero, add_zero,
      real_inner_comm (forceG μ q B V (X t))]
  rw [add_assoc, key, hc]
  field_simp
  push_cast
  ring

/-- **Kinetic energy identity**: `K(t) = K(0) − q (V(X t) − V(X 0))`. -/
theorem kinetic_energy_identity {m q μ : ℝ} {B : Space → Space} {V : Space → ℝ}
    {X : ℝ → Space} {v : ℝ → ℝ} (h : ElectricOrbit m q μ B V X v) (hm : m ≠ 0)
    (hB : ∀ t, DifferentiableAt ℝ (fun y => ‖B y‖) (X t))
    (hV : ∀ t, DifferentiableAt ℝ V (X t)) (t : ℝ) :
    hamiltonian m μ B (X t) (v t) =
      hamiltonian m μ B (X 0) (v 0) - q * (V (X t) - V (X 0)) := by
  have hD := energyE_hasDerivAt h hm hB hV
  have := is_const_of_deriv_eq_zero (fun s => (hD s).differentiableAt) (fun s => (hD s).deriv)
    t 0
  simp only [energyE, hamiltonian] at this ⊢
  linarith

/-- **Effect of the voltage on the velocity** for a flux potential `∇V = Φ′ ∇ψ`: the electric
part is `d⁻¹ Φ′ (b × ∇ψ)`, so it changes a coordinate `A` at the rate
`(Φ′/d) ∇A · (b × ∇ψ)`, which vanishes for `A = ψ`. -/
theorem velocity_sub_magnetic {m q μ c v : ℝ} (hq : q ≠ 0) {B : Space → Space}
    {V ψ : Space → ℝ} {x : Space} (hgrad : gradient V x = c • gradient ψ x) :
    (BstarPar m q B v x)⁻¹ • (v • Bstar m q B v x + q⁻¹ • cross (bhat B x) (forceG μ q B V x)) -
      (BstarPar m q B v x)⁻¹ • (v • Bstar m q B v x + (μ / q) • cross (bhat B x) (gradAbsB B x))
      = ((BstarPar m q B v x)⁻¹ * c) • cross (bhat B x) (gradient ψ x) := by
  rw [forceG, hgrad, cross_add_right, cross_smul_right, cross_smul_right, cross_smul_right,
    ← smul_sub]
  simp only [smul_add, smul_smul, div_eq_mul_inv]
  rw [show q⁻¹ * (q * c) = c by field_simp, mul_comm q⁻¹ μ]
  module

/-- **Flux label drift with a flux potential.** If `B · ∇ψ = 0` and `∇V = Φ′ ∇ψ` along the orbit,
`ψ(X)` changes at exactly the magnetic rate `LabelDrift.rate`. -/
theorem flux_rate_eq {m q μ : ℝ} {B : Space → Space} {V ψ : Space → ℝ} {X : ℝ → Space}
    {v : ℝ → ℝ} (h : ElectricOrbit m q μ B V X v) (hq : q ≠ 0) {t c : ℝ}
    (hψ : DifferentiableAt ℝ ψ (X t)) (along : ⟪gradient ψ (X t), B (X t)⟫ = 0)
    (hgrad : gradient V (X t) = c • gradient ψ (X t)) :
    HasDerivAt (fun s => ψ (X s)) (LabelDrift.rate B ψ m q μ (X t, v t)) t := by
  have hd := (hψ.hasGradientAt.hasFDerivAt).comp_hasDerivAt t (h.hX t)
  refine hd.congr_deriv ?_
  rw [InnerProductSpace.toDual_apply_apply]
  simp only [LabelDrift.rate, forceG, hgrad, Bstar, cross_add_right, cross_smul_right,
    inner_smul_right, inner_add_right, inner_cross_self₂, along]
  field_simp
  ring

/-! ### Grönwall bound on the flux excursion -/

/-- **Comparison lemma.** `u(0) = 0` and `|u′| ≤ a + c|u|` on `[0, T]` give
`|u t| ≤ a (e^{ct} − 1)/c` (`= a t` for `c = 0`), i.e. `gronwallBound 0 c a t`. -/
theorem abs_le_of_deriv_le {u u' : ℝ → ℝ} {a c T : ℝ} (h0 : u 0 = 0)
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (u' t) t) (hb : ∀ t ∈ Icc 0 T, |u' t| ≤ a + c * |u t|) :
    ∀ t ∈ Icc 0 T, |u t| ≤ gronwallBound 0 c a t := by
  have hcont : ContinuousOn u (Icc 0 T) := fun s hs => (hu s hs).continuousAt.continuousWithinAt
  have := norm_le_gronwallBound_of_norm_deriv_right_le (f := u) (f' := u') (δ := 0) (K := c)
    (ε := a) (a := 0) (b := T) hcont (fun s hs => (hu s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
    (by simp [h0]) (fun s hs => by
      simpa only [Real.norm_eq_abs, mul_comm c, add_comm] using hb s ⟨hs.1, hs.2.le⟩)
  intro t ht
  simpa only [Real.norm_eq_abs, sub_zero] using this t ht

/-- The closed form of the bound for `c ≠ 0`. -/
theorem gronwallBound_zero_eq {c a t : ℝ} (hc : c ≠ 0) :
    gronwallBound 0 c a t = a * (exp (c * t) - 1) / c := by
  rw [gronwallBound_of_K_ne_0 hc]; ring

/-- **`flux_excursion`.** Vacuum field, flux potential `V = Φ ∘ ψ` with `Φ` `L`-Lipschitz,
`B · ∇ψ = 0`, `m, μ ≥ 0` and `|∇ψ| |∇|B|| 2/(|q||B|²) ≤ A` along the orbit on `[0, T]`. Then
`|ψ(X t) − ψ(X 0)| ≤ A K(0) (e^{ct} − 1)/c`, `c = A |q| L`, in the form `gronwallBound`. -/
theorem flux_excursion {m q μ A L T : ℝ} {B : Space → Space} {Φ : ℝ → ℝ} {ψ : Space → ℝ}
    {X : ℝ → Space} {v : ℝ → ℝ}
    (h : ElectricOrbit m q μ B (fun x => Φ (ψ x)) X v) (hm0 : 0 < m) (hμ : 0 ≤ μ)
    (hq : q ≠ 0) (hA : 0 ≤ A)
    (hΦ : ∀ s s', |Φ s - Φ s'| ≤ L * |s - s'|) (hΦd : Differentiable ℝ Φ)
    (hψ : Differentiable ℝ ψ) (hB : ∀ t, DifferentiableAt ℝ (fun y => ‖B y‖) (X t))
    (nzero : ∀ t ∈ Icc 0 T, B (X t) ≠ 0) (diff : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ B (X t))
    (nocurl : ∀ t ∈ Icc 0 T, curl (fderiv ℝ B (X t)) = 0)
    (along : ∀ t ∈ Icc 0 T, ⟪gradient ψ (X t), B (X t)⟫ = 0)
    (bound : ∀ t ∈ Icc 0 T,
      2 / (|q| * ‖B (X t)‖ ^ 2) * (‖gradient ψ (X t)‖ * ‖gradAbsB B (X t)‖) ≤ A) :
    ∀ t ∈ Icc 0 T, |ψ (X t) - ψ (X 0)| ≤
      gronwallBound 0 (A * |q| * L) (A * hamiltonian m μ B (X 0) (v 0)) t := by
  have hV : ∀ t, DifferentiableAt ℝ (fun x => Φ (ψ x)) (X t) := fun t =>
    (hΦd _).comp _ (hψ _)
  have hgrad : ∀ x, gradient (fun x => Φ (ψ x)) x = deriv Φ (ψ x) • gradient ψ x := by
    intro x
    have hi := (hΦd (ψ x)).hasDerivAt.comp_hasFDerivAt x (hψ x).hasGradientAt.hasFDerivAt
    have hg : HasGradientAt (fun x => Φ (ψ x)) (deriv Φ (ψ x) • gradient ψ x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hi using 1
      · rfl
      · rw [map_smul]
    exact hg.gradient
  have hK := kinetic_energy_identity h hm0.ne' hB hV
  refine abs_le_of_deriv_le (u := fun t => ψ (X t) - ψ (X 0))
    (u' := fun t => LabelDrift.rate B ψ m q μ (X t, v t)) (by simp) (fun t ht => ?_)
    (fun t ht => ?_)
  · exact (flux_rate_eq h hq (hψ _) (along t ht) (hgrad _)).sub_const _
  · have hr := LabelDrift.abs_rate_vacuum_le (L := ψ) (q := q) (nzero t ht) (diff t ht)
      (nocurl t ht) hm0.le hμ (v t)
    have hH0 : 0 ≤ hamiltonian m μ B (X t) (v t) := by
      simp only [hamiltonian]; positivity
    have hKt : hamiltonian m μ B (X t) (v t) ≤
        hamiltonian m μ B (X 0) (v 0) + |q| * (L * |ψ (X t) - ψ (X 0)|) := by
      rw [hK t]
      have := hΦ (ψ (X t)) (ψ (X 0))
      have : -(q * (Φ (ψ (X t)) - Φ (ψ (X 0)))) ≤ |q| * (L * |ψ (X t) - ψ (X 0)|) := by
        rw [neg_le, ← neg_mul]
        calc -|q| * (L * |ψ (X t) - ψ (X 0)|) ≤ -|q| * |Φ (ψ (X t)) - Φ (ψ (X 0))| :=
              mul_le_mul_of_nonpos_left this (by simp)
          _ = -(|q * (Φ (ψ (X t)) - Φ (ψ (X 0)))|) := by rw [abs_mul]; ring
          _ ≤ q * (Φ (ψ (X t)) - Φ (ψ (X 0))) := neg_abs_le _
      linarith
    have hstep : |LabelDrift.rate B ψ m q μ (X t, v t)| ≤
        A * hamiltonian m μ B (X t) (v t) := by
      refine hr.trans ?_
      calc 2 * hamiltonian m μ B (X t) (v t) / (|q| * ‖B (X t)‖ ^ 2) *
            (‖gradient ψ (X t)‖ * ‖gradAbsB B (X t)‖)
          = hamiltonian m μ B (X t) (v t) * (2 / (|q| * ‖B (X t)‖ ^ 2) *
            (‖gradient ψ (X t)‖ * ‖gradAbsB B (X t)‖)) := by ring
        _ ≤ hamiltonian m μ B (X t) (v t) * A := mul_le_mul_of_nonneg_left (bound t ht) hH0
        _ = A * hamiltonian m μ B (X t) (v t) := by ring
    calc _ ≤ A * hamiltonian m μ B (X t) (v t) := hstep
      _ ≤ A * (hamiltonian m μ B (X 0) (v 0) + |q| * (L * |ψ (X t) - ψ (X 0)|)) :=
          mul_le_mul_of_nonneg_left hKt hA
      _ = A * hamiltonian m μ B (X 0) (v 0) + A * |q| * L * |ψ (X t) - ψ (X 0)| := by ring

/-! ### Confinement by static energy boxes -/

section Boxes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

omit [NormedSpace ℝ E] [ProperSpace E] in
/-- **Trapping, forward in time.** `W` open, `H` continuous on `closure W`, `e < H` on the
frontier of `W`. A curve continuous on `[0, c]` that starts in `W` with `H ≤ e`, and along which
`H` is stationary while it is in `W`, stays in `W`. This is the source's first-departure
argument: up to the first departure `H` is conserved, contradicting the frontier inequality. -/
theorem stays_in_forward {W : Set E} (hW : IsOpen W) {H : E → ℝ} {e : ℝ}
    (front : ∀ w ∈ frontier W, e < H w) (hH : ContinuousOn H (closure W)) {c : ℝ}
    {α : ℝ → E} (hα : ContinuousOn α (Icc 0 c))
    (hder : ∀ t ∈ Icc 0 c, α t ∈ W → HasDerivAt (fun s => H (α s)) 0 t)
    (hstart : α 0 ∈ W) (hbirth : H (α 0) ≤ e) : ∀ t ∈ Icc 0 c, α t ∈ W := by
  let S : Set ℝ := {t | α t ∈ W ∧ H (α t) = H (α 0)}
  suffices hS : Icc 0 c ⊆ S from fun t ht => (hS ht).1
  rcases lt_or_ge c 0 with hc | hc
  · intro t ht; exact absurd (ht.1.trans ht.2) (not_le.mpr hc)
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ⟨hstart, rfl⟩ ?_
  · refine isClosed_of_closure_subset fun t ht => ?_
    have htI : t ∈ Icc 0 c := closure_minimal inter_subset_right isClosed_Icc ht
    have hcw : ContinuousWithinAt α (S ∩ Icc 0 c) t := (hα t htI).mono inter_subset_right
    have hαt : α t ∈ closure W := hcw.mem_closure ht fun s hs => hs.1.1
    have hg : H (α t) ∈ closure {H (α 0)} :=
      ((hH _ hαt).comp hcw fun s hs => subset_closure hs.1.1).mem_closure ht
        fun s hs => hs.1.2
    rw [closure_singleton, mem_singleton_iff] at hg
    refine ⟨⟨?_, hg⟩, htI⟩
    by_contra hw
    have hf : α t ∈ frontier W := ⟨hαt, by rwa [hW.interior_eq]⟩
    have := front _ hf
    rw [hg] at this
    exact absurd hbirth (not_le.mpr this)
  · rintro x ⟨hxS, hxI⟩
    have hIcc : Icc 0 c ∈ 𝓝[≥] x := Icc_mem_nhdsGE_of_mem ⟨hxI.1, hxI.2⟩
    have hev : ∀ᶠ y in 𝓝[≥] x, α y ∈ W :=
      nhdsWithin_le_of_mem hIcc ((hα x (Ico_subset_Icc_self hxI)).preimage_mem_nhdsWithin
        (hW.mem_nhds hxS.1))
    obtain ⟨u, hu, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset.mp (inter_mem hev hIcc))
    have hu' : x < u := hu
    refine mem_of_superset (Ioo_mem_nhdsGT hu') fun y hy => ?_
    have hyW : α y ∈ W := (hsub ⟨hy.1.le, hy.2⟩).1
    have hall : ∀ z ∈ Icc x y, α z ∈ W ∧ z ∈ Icc 0 c := fun z hz =>
      hsub ⟨hz.1, hz.2.trans_lt hy.2⟩
    have hconst := constant_of_has_deriv_right_zero (f := fun s => H (α s)) (a := x) (b := y)
      (fun z hz => (hder z (hall z hz).2 (hall z hz).1).continuousAt.continuousWithinAt)
      (fun z hz => (hder z (hall z (Ico_subset_Icc_self hz)).2
        (hall z (Ico_subset_Icc_self hz)).1).hasDerivWithinAt) y ⟨hy.1.le, le_rfl⟩
    exact ⟨hyW, hconst.trans hxS.2⟩

omit [NormedSpace ℝ E] [ProperSpace E] in
/-- **Trapping in both time directions** on `[-c, c]`, by reflecting time. -/
theorem stays_in_of_energy_box {W : Set E} (hW : IsOpen W) {H : E → ℝ} {e : ℝ}
    (front : ∀ w ∈ frontier W, e < H w) (hH : ContinuousOn H (closure W)) {c : ℝ}
    {α : ℝ → E} (hα : ContinuousOn α (Icc (-c) c))
    (hder : ∀ t ∈ Icc (-c) c, α t ∈ W → HasDerivAt (fun s => H (α s)) 0 t)
    (hstart : α 0 ∈ W) (hbirth : H (α 0) ≤ e) : ∀ t ∈ Icc (-c) c, α t ∈ W := by
  rintro t ⟨ht1, ht2⟩
  have hc : 0 ≤ c := by linarith
  rcases le_total 0 t with h | h
  · exact stays_in_forward hW front hH (hα.mono (Icc_subset_Icc (by linarith) le_rfl))
      (fun s hs hw => hder s ⟨by linarith [hs.1], hs.2⟩ hw) hstart hbirth t ⟨h, ht2⟩
  · have hβ : ContinuousOn (fun s => α (-s)) (Icc 0 c) :=
      hα.comp continuous_neg.continuousOn fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have := stays_in_forward (α := fun s => α (-s)) (c := c) hW front hH hβ
      (fun s hs hw => by
        have hd := (hder (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ hw).scomp s
          (hasDerivAt_neg s)
        simpa [Function.comp_def] using hd)
      (by simpa using hstart) (by simpa using hbirth) (-t) ⟨by linarith, by linarith⟩
    simpa using this

/-- **Global orbit from a static energy box** (`fluxBand_of_energy_boxes`, abstract form). Let
`f` be `C¹` on an open regular set `U`, `H` continuous on `closure W` and stationary along
solutions while they are in `W`, and `W` open with compact closure in `U`. If
`H(z₀) ≤ e < H` on the frontier of `W`, there is a global solution through `z₀` staying in `W`,
and every partial solution on `[-c, c]` from `z₀` stays in `W`. -/
theorem exists_global_of_energy_box {f : E → E} {U W : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (hW : IsOpen W) (hWc : IsCompact (closure W))
    (hWU : closure W ⊆ U) {H : E → ℝ} {e : ℝ} (front : ∀ w ∈ frontier W, e < H w)
    (hH : ContinuousOn H (closure W))
    (cons : ∀ (α : ℝ → E) (t : ℝ), HasDerivAt α (f (α t)) t → α t ∈ W →
      HasDerivAt (fun s => H (α s)) 0 t)
    {z₀ : E} (hz₀ : z₀ ∈ W) (hbirth : H z₀ ≤ e) :
    (∃ γ : ℝ → E, γ 0 = z₀ ∧ ∀ t, HasDerivAt γ (f (γ t)) t ∧ γ t ∈ W) ∧
      ∀ (c : ℝ) (α : ℝ → E), α 0 = z₀ →
        (∀ t ∈ Icc (-c) c, HasDerivAt α (f (α t)) t) → ∀ t ∈ Icc (-c) c, α t ∈ W := by
  have trapped : ∀ (c : ℝ) (α : ℝ → E), α 0 = z₀ →
      (∀ t ∈ Icc (-c) c, HasDerivAt α (f (α t)) t) → ∀ t ∈ Icc (-c) c, α t ∈ W := by
    intro c α h0 hα
    exact stays_in_of_energy_box hW front hH
      (fun s hs => (hα s hs).continuousAt.continuousWithinAt)
      (fun s hs hw => cons α s (hα s hs) hw) (h0 ▸ hz₀) (h0 ▸ hbirth)
  have hbd : ODEGlobal.APrioriBounded f U z₀ := fun T =>
    ⟨closure W, hWc, hWU, fun c _ α h0 hα t ht => subset_closure (trapped c α h0 hα t ht)⟩
  obtain ⟨γ, hγ0, hγ⟩ := ODEGlobal.exists_global_of_apriori hU hf (hWU (subset_closure hz₀)) hbd
  refine ⟨⟨γ, hγ0, fun t => ⟨hγ t, ?_⟩⟩, trapped⟩
  exact trapped |t| γ hγ0 (fun s _ => hγ s) t ⟨neg_abs_le t, le_abs_self t⟩

end Boxes

end PlasmaLean.Contract.Electric
