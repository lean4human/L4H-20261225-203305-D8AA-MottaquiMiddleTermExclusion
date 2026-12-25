import Target
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

private lemma not_semiprime_of_three_factors {a b c n : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hn : n = a * b * c) :
    ¬ mkSemiprime n := by
  rintro ⟨p, q, hp, hq, hpq⟩
  have h1 : a ≠ 1 := by omega
  obtain ⟨t, ht, hta⟩ := Nat.exists_prime_and_dvd h1
  have htdvd : t ∣ p * q := by
    rw [← hpq, hn]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hta b) c
  have htpq : t ∣ p ∨ t ∣ q := ht.dvd_mul.mp htdvd
  have hkey : ∀ {u v : ℕ}, u.Prime → v.Prime → t = u → u * v = a * b * c → False := by
    intro u v hu hv htu huv
    obtain ⟨a', ha'⟩ := hta
    rw [htu] at ha'
    have ha'pos : 1 ≤ a' := by
      rcases Nat.eq_zero_or_pos a' with rfl | hpos
      · simp at ha'; omega
      · exact hpos
    have hmul : u * v = u * (a' * b * c) := by
      rw [huv, ha']
      ring
    have hv_eq : v = a' * b * c := Nat.eq_of_mul_eq_mul_left hu.pos hmul
    have hcdvd : c ∣ v := ⟨a' * b, by rw [hv_eq]; ring⟩
    rcases hv.eq_one_or_self_of_dvd c hcdvd with hc1 | hcv
    · omega
    · have h1eq : a' * b * c = 1 * c := by rw [← hv_eq, hcv, one_mul]
      have hab1 : a' * b = 1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < c) h1eq
      have hab2 : 2 ≤ a' * b := by nlinarith
      omega
  rcases htpq with htp | htq
  · exact hkey hp hq ((hp.eq_one_or_self_of_dvd t htp).resolve_left ht.ne_one) (by rw [← hpq, hn])
  · exact hkey hq hp ((hq.eq_one_or_self_of_dvd t htq).resolve_left ht.ne_one) (by rw [mul_comm, ← hpq, hn])

private lemma not_semiprime_of_prime {n : ℕ} (hn : n.Prime) : ¬ mkSemiprime n := by
  rintro ⟨p, q, hp, hq, hpq⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  rcases hn.eq_one_or_self_of_dvd p ⟨q, hpq⟩ with hp1 | hpn
  · omega
  · have : p * q = p * 1 := by rw [← hpq, hpn, mul_one]
    have : q = 1 := Nat.eq_of_mul_eq_mul_left hp.pos this
    omega

private lemma prime_of_semiprime_sq {r : ℕ} (h : mkSemiprime (r ^ 2)) : r.Prime := by
  rcases h with ⟨p, q, hp, hq, hpq⟩
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hle : r ≤ 1 := by omega
    have hsq : r ^ 2 ≤ 1 := by nlinarith
    have hpq4 : 4 ≤ p * q := by
      have := hp.two_le
      have := hq.two_le
      nlinarith
    omega
  obtain ⟨t, ht, htr⟩ := Nat.exists_prime_and_dvd (by omega : r ≠ 1)
  obtain ⟨k, hk⟩ := htr
  rcases Nat.lt_trichotomy k 1 with hk0 | hk1 | hk2
  · have : k = 0 := by omega
    subst this; simp at hk; omega
  · subst hk1
    rw [hk, mul_one]
    exact ht
  · exfalso
    have h3 : r ^ 2 = t * t * (k * k) := by rw [hk]; ring
    exact not_semiprime_of_three_factors ht.two_le ht.two_le (by nlinarith) h3 ⟨p, q, hp, hq, hpq⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro r hr
  rcases hr with ⟨hsq, hmid, hhi⟩
  have hrp : r.Prime := prime_of_semiprime_sq hsq
  have hr2 : r ≠ 2 := by
    rintro rfl
    exact not_semiprime_of_prime (by decide : Nat.Prime 5) hmid
  have hr3 : r ≠ 3 := by
    rintro rfl
    exact not_semiprime_of_prime (by decide : Nat.Prime 11) hhi
  have hr5 : 5 ≤ r := by
    have := hrp.two_le
    by_contra hlt
    have : r = 4 := by omega
    subst this
    exact (by decide : ¬ Nat.Prime 4) hrp
  have hodd : r % 2 = 1 := by
    rcases hrp.eq_two_or_odd with rfl | h
    · exact absurd rfl hr2
    · exact h
  obtain ⟨m, hm⟩ : ∃ m : ℕ, r = 2 * m + 1 := ⟨r / 2, by omega⟩
  have hm2 : 2 ≤ m := by omega
  have h2dvd : 2 ∣ r ^ 2 + 1 := by
    refine ⟨2 * m ^ 2 + 2 * m + 1, ?_⟩
    rw [hm]; ring
  obtain ⟨p, hp⟩ := h2dvd
  refine ⟨p, hp.symm, ?_⟩
  intro hrunp
  have hp2 : mkSemiprime (p ^ 2 + 2) := hrunp.2.2
  let u : ℕ := 2 * m ^ 2 + 1
  let v : ℕ := 2 * m ^ 2 + 4 * m + 3
  have hprod4 : 4 * (p ^ 2 + 2) = 4 * (u * v) := by
    have h2p : 2 * p = (2 * m + 1) ^ 2 + 1 := by rw [← hm]; exact hp.symm
    have h4p : 4 * (p ^ 2 + 2) = (2 * p) ^ 2 + 8 := by ring
    rw [h4p, h2p]
    dsimp [u, v]
    ring
  have hprod : p ^ 2 + 2 = u * v := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 4) hprod4
  have hu_ge : 9 ≤ u := by dsimp [u]; nlinarith
  have hv_ge : 19 ≤ v := by dsimp [v]; nlinarith
  have hnot3 : ¬ (3 ∣ r) := by
    intro h3
    rcases hrp.eq_one_or_self_of_dvd 3 h3 with h31 | h3r
    · omega
    · exact hr3 h3r.symm
  have hmod3 : r % 3 = 1 ∨ r % 3 = 2 := by omega
  rcases hmod3 with hmod1 | hmod2
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, m = 3 * k := ⟨m / 3, by omega⟩
    have h3v : 3 ∣ v := by
      refine ⟨6 * k ^ 2 + 4 * k + 1, ?_⟩
      dsimp [v]; rw [hk]; ring
    obtain ⟨w, hw⟩ := h3v
    have hw_ge : 2 ≤ w := by omega
    have h3fac : p ^ 2 + 2 = 3 * w * u := by rw [hprod, hw]; ring
    exact not_semiprime_of_three_factors (by omega) hw_ge (by omega) h3fac hp2
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, m = 3 * k + 2 := ⟨m / 3, by omega⟩
    have h3u : 3 ∣ u := by
      refine ⟨6 * k ^ 2 + 8 * k + 3, ?_⟩
      dsimp [u]; rw [hk]; ring
    obtain ⟨w, hw⟩ := h3u
    have hw_ge : 2 ≤ w := by omega
    have h3fac : p ^ 2 + 2 = 3 * w * v := by rw [hprod, hw]
    exact not_semiprime_of_three_factors (by omega) hw_ge (by omega) h3fac hp2
