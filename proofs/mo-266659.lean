import OMAStatements.S_mo_266659
import Mathlib

open OMA.S_mo_266659

theorem OMA.solution : type_of% @OMA.S_mo_266659.main := by
  intro R _ inf _ hi _ hs p q e f hp hq he hf hpe hpf hqe hqf
  have cz {e : R} (he : IsIdempotentElem e) (x : R) : e * x * (1 - e) = 0 := by
    have h : e * e = e := he
    have k z : e * (e * z) = e * z := by rw [← mul_assoc, h]
    have := (hs _ (e + e * x * (1 - e)) he.one_sub (by
      simp [IsIdempotentElem, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, k, h])).1 (by
      simp [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, k, h])
    simpa [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, k, h] using this
  have c {e : R} (he : IsIdempotentElem e) (x : R) : e * x = x * e := by
    have : e * x - x * e = e * x * (1 - e) - (1 - e) * x * (1 - (1 - e)) := by noncomm_ring
    rw [cz he, cz he.one_sub] at this
    simpa [sub_eq_zero] using this
  have m {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) : IsIdempotentElem (p * q) :=
    hp.mul_of_commute (c hq p).symm hq
  have ie {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) : inf p q = p * q := by
    obtain ⟨hm, ⟨m1, -⟩, ⟨m2, -⟩, g⟩ := hi p q hp hq
    obtain ⟨h1, -⟩ := g _ (m hp hq) ⟨by rw [mul_assoc, c hq p, ← mul_assoc, hp.eq], by rw [← mul_assoc, hp.eq]⟩
      ⟨by rw [mul_assoc, hq.eq], by rw [← mul_assoc, c hq p, mul_assoc, hq.eq]⟩
    calc inf p q = inf p q * p * q := by rw [m1, m2]
      _ = inf p q * (p * q) := mul_assoc ..
      _ = p * q * inf p q := c hm _
      _ = p * q := h1
  have hep : e * p = 0 := by rw [← c hp e, hpe]
  have hfq : f * q = 0 := by rw [← c hq f, hqf]
  have heq : e * q = 0 := by rw [← c hq e, hqe]
  have hz : p * q * (e * f) = 0 := by rw [mul_assoc, ← mul_assoc q, hqe, zero_mul, mul_zero]
  have hid : IsIdempotentElem (p * q + e * f) := by
    simp [IsIdempotentElem, mul_add, add_mul, (m hp hq).eq, (m he hf).eq, hz, (c (m hp hq) _).symm.trans hz]
  rw [ie (by simp [IsIdempotentElem, add_mul, mul_add, hp.eq, he.eq, hpe, hep] : IsIdempotentElem (p + e))
    (by simp [IsIdempotentElem, add_mul, mul_add, hq.eq, hf.eq, hqf, hfq] : IsIdempotentElem (q + f)),
    ie hp hq, ie he hf, show (p + e) * (q + f) = p * q + e * f by simp [add_mul, mul_add, hpf, heq]]
  exact ⟨hid, hid⟩
