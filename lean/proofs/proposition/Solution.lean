import Mathlib
import Target
import OAI.NumberTheory.PowerFree.MediumDegree

open Filter Asymptotics
open scoped Topology

theorem powerFreeIntegerDvd {r : Nat} {z : Int}
    (h : ∀ p : Nat, p.Prime → ¬ (p : Int) ^ r ∣ z)
    {a : Int} (ha : a ^ r ∣ z) : IsUnit a := by
  by_contra hunit
  have hn : a.natAbs ≠ 1 := by simpa [Int.isUnit_iff_natAbs_eq] using hunit
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn
  exact h p hp ((pow_dvd_pow_of_dvd (Int.natCast_dvd.mpr hd) r).trans ha)

theorem positiveCountAsymptotic_isInfinite (A : Set Nat) (δ : ℝ) (hδ : 0 < δ)
    (h : (fun X : ℝ => ((A ∩ Set.Icc 1 ⌊X⌋₊).ncard : ℝ) - δ * X) =o[atTop]
      (fun X : ℝ => X)) : A.Infinite := by
  intro hfin
  have hev := h.bound (c := δ / 2) (by positivity : 0 < δ / 2)
  have hlarge := eventually_ge_atTop (2 * ((A.ncard : ℝ) + 1) / δ)
  obtain ⟨X,hX,hlen⟩ := (hev.and hlarge).exists
  have hXge : 0 ≤ X := (by positivity : 0 ≤ 2 * ((A.ncard : ℝ) + 1) / δ).trans hlen
  have hupper : ((A ∩ Set.Icc 1 ⌊X⌋₊).ncard : ℝ) ≤ A.ncard := by
    exact_mod_cast Set.ncard_le_ncard Set.inter_subset_left hfin
  have hlen' := (div_le_iff₀ hδ).mp hlen
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hXge] at hX
  have hlower := (abs_le.mp hX).1
  nlinarith


open OAI.QuarticPowerFree

theorem erdos978LocallyAdmissible (f : Polynomial Int) (k : Nat)
    (h : ∀ p : Nat, p.Prime → ∃ n : Nat, ¬ (p : Int) ^ k ∣ f.eval (n : Int)) :
    LocallyAdmissible f k := by
  classical
  intro p hp
  obtain ⟨n,hn⟩ := h p hp
  let q := p ^ k
  let r := n % q
  have hq : 0 < q := pow_pos hp.pos _
  have hr : r < q := Nat.mod_lt n hq
  have hd : (q : Int) ∣ (n : Int) - (r : Int) := by
    rw [← Nat.cast_sub (Nat.mod_le n q)]
    exact Int.natCast_dvd.mpr (Nat.dvd_sub_mod n)
  have hnot : ¬ (q : Int) ∣ f.eval (r : Int) := by
    intro he
    have hh := dvd_trans hd (Polynomial.sub_dvd_eval_sub (n : Int) (r : Int) f)
    have hsum := dvd_add hh he
    apply hn
    simpa only [sub_add_cancel, q, Nat.cast_pow] using hsum
  change ((Finset.range q).filter fun a : Nat => (q : Int) ∣ f.eval (a : Int)).card < q
  have hlt : ((Finset.range q).filter fun a : Nat => (q : Int) ∣ f.eval (a : Int)).card <
      (Finset.range q).card := by
    apply lt_of_le_of_ne (Finset.card_filter_le ..)
    intro he
    have hf := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) he.ge
    have hm : r ∈ (Finset.range q).filter (fun a : Nat => (q : Int) ∣ f.eval (a : Int)) := by
      rw [hf]
      exact Finset.mem_range.mpr hr
    exact hnot (Finset.mem_filter.mp hm).2
  simpa only [Finset.card_range] using hlt

theorem erdos978CountEq (f : Polynomial Int) (k : Nat) (X : ℝ) :
    count f k X =
      ({n : Nat | ∀ p : Nat, p.Prime → ¬ (p : Int) ^ k ∣ f.eval (n : Int)} ∩
        Set.Icc 1 ⌊X⌋₊).ncard := by
  classical
  unfold count
  rw [← Set.ncard_coe_finset]
  congr 1
  ext n
  rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, PowerFree]
  tauto

theorem erdos978FromPriorDensity
    (d : ∀ f : Polynomial Int, Irreducible (f.map (Int.castRingHom ℚ)) →
      5 ≤ f.natDegree → LocallyAdmissible f (f.natDegree - 2) →
      DensityStatement f (f.natDegree - 2)) :
    wishpool_target_prop := by
  intro f hirr hdeg hnpow _ hloc
  have hne : f.natDegree ≠ 4 := by
    intro he
    exact hnpow ⟨2, by simpa using he⟩
  have hprim := hirr.isPrimitive (by omega : f.natDegree ≠ 0)
  have hq := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hirr
  obtain ⟨_,hpos,hcount⟩ := d f hq (by omega) (erdos978LocallyAdmissible f _ hloc)
  simp_rw [erdos978CountEq] at hcount
  exact (positiveCountAsymptotic_isInfinite _ _ hpos hcount).mono
    (fun _ h => fun _ ha => powerFreeIntegerDvd h ha)

theorem wishpool_solution : wishpool_target_prop :=
  erdos978FromPriorDensity OAI.QuarticPowerFree.density_ge_five
