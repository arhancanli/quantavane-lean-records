import TK64RI.Tab
import TK64RI.MI0
import TK64RI.MI1
import TK64RI.MI2
import TK64RI.MI3
import TK64RI.MI4
import TK64RI.MI5
import TK64RI.MI6
import TK64RI.MI7
import TK64RI.MI8
import TK64RI.MI9
import TK64RI.MI10
import TK64RI.MI11
import TK64RI.MI12
import TK64RI.PI0
import TK64RI.PI1
import TK64RI.PI2
import TK64RI.PI3
import TK64RI.PI4
import TK64RI.PI5
import TK64RI.PI6
import TK64RI.PI7
import TK64RI.PI8
import TK64RI.PI9
import TK64RI.PI10
import TK64RI.PI11
import TK64RI.PI12
import TK64RI.PI13
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace TK64R
noncomputable section
theorem hm_0_0 : ∀ l, 0 ≤ l → l < 4161 → (dot (pt l) (ent 0 0) != 0 || maskLine 0 l) = true := by
  intro l h1 h2
  by_cases c_mk_0_0_0 : l < 4100
  · exact allR_spec 0 4100 _ mk_0_0_0 l (by omega) (by omega)
  by_cases c_mk_0_0_1 : l < 4104
  · exact allR_spec 4100 4 _ mk_0_0_1 l (by omega) (by omega)
  by_cases c_mk_0_0_2 : l < 4108
  · exact allR_spec 4104 4 _ mk_0_0_2 l (by omega) (by omega)
  by_cases c_mk_0_0_3 : l < 4112
  · exact allR_spec 4108 4 _ mk_0_0_3 l (by omega) (by omega)
  by_cases c_mk_0_0_4 : l < 4116
  · exact allR_spec 4112 4 _ mk_0_0_4 l (by omega) (by omega)
  by_cases c_mk_0_0_5 : l < 4120
  · exact allR_spec 4116 4 _ mk_0_0_5 l (by omega) (by omega)
  by_cases c_mk_0_0_6 : l < 4124
  · exact allR_spec 4120 4 _ mk_0_0_6 l (by omega) (by omega)
  by_cases c_mk_0_0_7 : l < 4128
  · exact allR_spec 4124 4 _ mk_0_0_7 l (by omega) (by omega)
  by_cases c_mk_0_0_8 : l < 4132
  · exact allR_spec 4128 4 _ mk_0_0_8 l (by omega) (by omega)
  by_cases c_mk_0_0_9 : l < 4136
  · exact allR_spec 4132 4 _ mk_0_0_9 l (by omega) (by omega)
  by_cases c_mk_0_0_10 : l < 4140
  · exact allR_spec 4136 4 _ mk_0_0_10 l (by omega) (by omega)
  by_cases c_mk_0_0_11 : l < 4144
  · exact allR_spec 4140 4 _ mk_0_0_11 l (by omega) (by omega)
  by_cases c_mk_0_0_12 : l < 4148
  · exact allR_spec 4144 4 _ mk_0_0_12 l (by omega) (by omega)
  by_cases c_mk_0_0_13 : l < 4152
  · exact allR_spec 4148 4 _ mk_0_0_13 l (by omega) (by omega)
  by_cases c_mk_0_0_14 : l < 4156
  · exact allR_spec 4152 4 _ mk_0_0_14 l (by omega) (by omega)
  by_cases c_mk_0_0_15 : l < 4160
  · exact allR_spec 4156 4 _ mk_0_0_15 l (by omega) (by omega)
  exact allR_spec 4160 1 _ mk_0_0_16 l (by omega) (by omega)
theorem hm_0_N : ∀ l, 0 ≤ l → l < 4161 → (dot (pt l) (ent 0 N) != 0 || maskLine 0 l) = true := by
  intro l h1 h2
  by_cases c_mk_0_N_0 : l < 4100
  · exact allR_spec 0 4100 _ mk_0_N_0 l (by omega) (by omega)
  by_cases c_mk_0_N_1 : l < 4104
  · exact allR_spec 4100 4 _ mk_0_N_1 l (by omega) (by omega)
  by_cases c_mk_0_N_2 : l < 4108
  · exact allR_spec 4104 4 _ mk_0_N_2 l (by omega) (by omega)
  by_cases c_mk_0_N_3 : l < 4112
  · exact allR_spec 4108 4 _ mk_0_N_3 l (by omega) (by omega)
  by_cases c_mk_0_N_4 : l < 4116
  · exact allR_spec 4112 4 _ mk_0_N_4 l (by omega) (by omega)
  by_cases c_mk_0_N_5 : l < 4120
  · exact allR_spec 4116 4 _ mk_0_N_5 l (by omega) (by omega)
  by_cases c_mk_0_N_6 : l < 4124
  · exact allR_spec 4120 4 _ mk_0_N_6 l (by omega) (by omega)
  by_cases c_mk_0_N_7 : l < 4128
  · exact allR_spec 4124 4 _ mk_0_N_7 l (by omega) (by omega)
  by_cases c_mk_0_N_8 : l < 4132
  · exact allR_spec 4128 4 _ mk_0_N_8 l (by omega) (by omega)
  by_cases c_mk_0_N_9 : l < 4136
  · exact allR_spec 4132 4 _ mk_0_N_9 l (by omega) (by omega)
  by_cases c_mk_0_N_10 : l < 4140
  · exact allR_spec 4136 4 _ mk_0_N_10 l (by omega) (by omega)
  by_cases c_mk_0_N_11 : l < 4144
  · exact allR_spec 4140 4 _ mk_0_N_11 l (by omega) (by omega)
  by_cases c_mk_0_N_12 : l < 4148
  · exact allR_spec 4144 4 _ mk_0_N_12 l (by omega) (by omega)
  by_cases c_mk_0_N_13 : l < 4152
  · exact allR_spec 4148 4 _ mk_0_N_13 l (by omega) (by omega)
  by_cases c_mk_0_N_14 : l < 4156
  · exact allR_spec 4152 4 _ mk_0_N_14 l (by omega) (by omega)
  by_cases c_mk_0_N_15 : l < 4160
  · exact allR_spec 4156 4 _ mk_0_N_15 l (by omega) (by omega)
  exact allR_spec 4160 1 _ mk_0_N_16 l (by omega) (by omega)
theorem hm_1_0 : ∀ l, 0 ≤ l → l < 4161 → (dot (pt l) (ent 1 0) != 0 || maskLine 1 l) = true := by
  intro l h1 h2
  by_cases c_mk_1_0_0 : l < 4100
  · exact allR_spec 0 4100 _ mk_1_0_0 l (by omega) (by omega)
  by_cases c_mk_1_0_1 : l < 4104
  · exact allR_spec 4100 4 _ mk_1_0_1 l (by omega) (by omega)
  by_cases c_mk_1_0_2 : l < 4108
  · exact allR_spec 4104 4 _ mk_1_0_2 l (by omega) (by omega)
  by_cases c_mk_1_0_3 : l < 4112
  · exact allR_spec 4108 4 _ mk_1_0_3 l (by omega) (by omega)
  by_cases c_mk_1_0_4 : l < 4116
  · exact allR_spec 4112 4 _ mk_1_0_4 l (by omega) (by omega)
  by_cases c_mk_1_0_5 : l < 4120
  · exact allR_spec 4116 4 _ mk_1_0_5 l (by omega) (by omega)
  by_cases c_mk_1_0_6 : l < 4124
  · exact allR_spec 4120 4 _ mk_1_0_6 l (by omega) (by omega)
  by_cases c_mk_1_0_7 : l < 4128
  · exact allR_spec 4124 4 _ mk_1_0_7 l (by omega) (by omega)
  by_cases c_mk_1_0_8 : l < 4132
  · exact allR_spec 4128 4 _ mk_1_0_8 l (by omega) (by omega)
  by_cases c_mk_1_0_9 : l < 4136
  · exact allR_spec 4132 4 _ mk_1_0_9 l (by omega) (by omega)
  by_cases c_mk_1_0_10 : l < 4140
  · exact allR_spec 4136 4 _ mk_1_0_10 l (by omega) (by omega)
  by_cases c_mk_1_0_11 : l < 4144
  · exact allR_spec 4140 4 _ mk_1_0_11 l (by omega) (by omega)
  by_cases c_mk_1_0_12 : l < 4148
  · exact allR_spec 4144 4 _ mk_1_0_12 l (by omega) (by omega)
  by_cases c_mk_1_0_13 : l < 4152
  · exact allR_spec 4148 4 _ mk_1_0_13 l (by omega) (by omega)
  by_cases c_mk_1_0_14 : l < 4156
  · exact allR_spec 4152 4 _ mk_1_0_14 l (by omega) (by omega)
  by_cases c_mk_1_0_15 : l < 4160
  · exact allR_spec 4156 4 _ mk_1_0_15 l (by omega) (by omega)
  exact allR_spec 4160 1 _ mk_1_0_16 l (by omega) (by omega)
theorem hm_1_N : ∀ l, 0 ≤ l → l < 4161 → (dot (pt l) (ent 1 N) != 0 || maskLine 1 l) = true := by
  intro l h1 h2
  by_cases c_mk_1_N_0 : l < 4
  · exact allR_spec 0 4 _ mk_1_N_0 l (by omega) (by omega)
  by_cases c_mk_1_N_1 : l < 8
  · exact allR_spec 4 4 _ mk_1_N_1 l (by omega) (by omega)
  by_cases c_mk_1_N_2 : l < 12
  · exact allR_spec 8 4 _ mk_1_N_2 l (by omega) (by omega)
  by_cases c_mk_1_N_3 : l < 16
  · exact allR_spec 12 4 _ mk_1_N_3 l (by omega) (by omega)
  by_cases c_mk_1_N_4 : l < 20
  · exact allR_spec 16 4 _ mk_1_N_4 l (by omega) (by omega)
  by_cases c_mk_1_N_5 : l < 24
  · exact allR_spec 20 4 _ mk_1_N_5 l (by omega) (by omega)
  by_cases c_mk_1_N_6 : l < 28
  · exact allR_spec 24 4 _ mk_1_N_6 l (by omega) (by omega)
  by_cases c_mk_1_N_7 : l < 32
  · exact allR_spec 28 4 _ mk_1_N_7 l (by omega) (by omega)
  by_cases c_mk_1_N_8 : l < 36
  · exact allR_spec 32 4 _ mk_1_N_8 l (by omega) (by omega)
  by_cases c_mk_1_N_9 : l < 40
  · exact allR_spec 36 4 _ mk_1_N_9 l (by omega) (by omega)
  by_cases c_mk_1_N_10 : l < 44
  · exact allR_spec 40 4 _ mk_1_N_10 l (by omega) (by omega)
  by_cases c_mk_1_N_11 : l < 48
  · exact allR_spec 44 4 _ mk_1_N_11 l (by omega) (by omega)
  by_cases c_mk_1_N_12 : l < 52
  · exact allR_spec 48 4 _ mk_1_N_12 l (by omega) (by omega)
  by_cases c_mk_1_N_13 : l < 56
  · exact allR_spec 52 4 _ mk_1_N_13 l (by omega) (by omega)
  by_cases c_mk_1_N_14 : l < 60
  · exact allR_spec 56 4 _ mk_1_N_14 l (by omega) (by omega)
  by_cases c_mk_1_N_15 : l < 64
  · exact allR_spec 60 4 _ mk_1_N_15 l (by omega) (by omega)
  exact allR_spec 64 4097 _ mk_1_N_16 l (by omega) (by omega)
theorem hm_2_0 : ∀ l, 0 ≤ l → l < 4161 → (dot (pt l) (ent 2 0) != 0 || maskLine 2 l) = true := by
  intro l h1 h2
  by_cases c_mk_2_0_0 : l < 4100
  · exact allR_spec 0 4100 _ mk_2_0_0 l (by omega) (by omega)
  by_cases c_mk_2_0_1 : l < 4104
  · exact allR_spec 4100 4 _ mk_2_0_1 l (by omega) (by omega)
  by_cases c_mk_2_0_2 : l < 4108
  · exact allR_spec 4104 4 _ mk_2_0_2 l (by omega) (by omega)
  by_cases c_mk_2_0_3 : l < 4112
  · exact allR_spec 4108 4 _ mk_2_0_3 l (by omega) (by omega)
  by_cases c_mk_2_0_4 : l < 4116
  · exact allR_spec 4112 4 _ mk_2_0_4 l (by omega) (by omega)
  by_cases c_mk_2_0_5 : l < 4120
  · exact allR_spec 4116 4 _ mk_2_0_5 l (by omega) (by omega)
  by_cases c_mk_2_0_6 : l < 4124
  · exact allR_spec 4120 4 _ mk_2_0_6 l (by omega) (by omega)
  by_cases c_mk_2_0_7 : l < 4128
  · exact allR_spec 4124 4 _ mk_2_0_7 l (by omega) (by omega)
  by_cases c_mk_2_0_8 : l < 4132
  · exact allR_spec 4128 4 _ mk_2_0_8 l (by omega) (by omega)
  by_cases c_mk_2_0_9 : l < 4136
  · exact allR_spec 4132 4 _ mk_2_0_9 l (by omega) (by omega)
  by_cases c_mk_2_0_10 : l < 4140
  · exact allR_spec 4136 4 _ mk_2_0_10 l (by omega) (by omega)
  by_cases c_mk_2_0_11 : l < 4144
  · exact allR_spec 4140 4 _ mk_2_0_11 l (by omega) (by omega)
  by_cases c_mk_2_0_12 : l < 4148
  · exact allR_spec 4144 4 _ mk_2_0_12 l (by omega) (by omega)
  by_cases c_mk_2_0_13 : l < 4152
  · exact allR_spec 4148 4 _ mk_2_0_13 l (by omega) (by omega)
  by_cases c_mk_2_0_14 : l < 4156
  · exact allR_spec 4152 4 _ mk_2_0_14 l (by omega) (by omega)
  by_cases c_mk_2_0_15 : l < 4160
  · exact allR_spec 4156 4 _ mk_2_0_15 l (by omega) (by omega)
  exact allR_spec 4160 1 _ mk_2_0_16 l (by omega) (by omega)
theorem hm_2_N : ∀ l, 0 ≤ l → l < 4161 → (dot (pt l) (ent 2 N) != 0 || maskLine 2 l) = true := by
  intro l h1 h2
  by_cases c_mk_2_N_0 : l < 4
  · exact allR_spec 0 4 _ mk_2_N_0 l (by omega) (by omega)
  by_cases c_mk_2_N_1 : l < 8
  · exact allR_spec 4 4 _ mk_2_N_1 l (by omega) (by omega)
  by_cases c_mk_2_N_2 : l < 12
  · exact allR_spec 8 4 _ mk_2_N_2 l (by omega) (by omega)
  by_cases c_mk_2_N_3 : l < 16
  · exact allR_spec 12 4 _ mk_2_N_3 l (by omega) (by omega)
  by_cases c_mk_2_N_4 : l < 20
  · exact allR_spec 16 4 _ mk_2_N_4 l (by omega) (by omega)
  by_cases c_mk_2_N_5 : l < 24
  · exact allR_spec 20 4 _ mk_2_N_5 l (by omega) (by omega)
  by_cases c_mk_2_N_6 : l < 28
  · exact allR_spec 24 4 _ mk_2_N_6 l (by omega) (by omega)
  by_cases c_mk_2_N_7 : l < 32
  · exact allR_spec 28 4 _ mk_2_N_7 l (by omega) (by omega)
  by_cases c_mk_2_N_8 : l < 36
  · exact allR_spec 32 4 _ mk_2_N_8 l (by omega) (by omega)
  by_cases c_mk_2_N_9 : l < 40
  · exact allR_spec 36 4 _ mk_2_N_9 l (by omega) (by omega)
  by_cases c_mk_2_N_10 : l < 44
  · exact allR_spec 40 4 _ mk_2_N_10 l (by omega) (by omega)
  by_cases c_mk_2_N_11 : l < 48
  · exact allR_spec 44 4 _ mk_2_N_11 l (by omega) (by omega)
  by_cases c_mk_2_N_12 : l < 52
  · exact allR_spec 48 4 _ mk_2_N_12 l (by omega) (by omega)
  by_cases c_mk_2_N_13 : l < 56
  · exact allR_spec 52 4 _ mk_2_N_13 l (by omega) (by omega)
  by_cases c_mk_2_N_14 : l < 60
  · exact allR_spec 56 4 _ mk_2_N_14 l (by omega) (by omega)
  by_cases c_mk_2_N_15 : l < 64
  · exact allR_spec 60 4 _ mk_2_N_15 l (by omega) (by omega)
  exact allR_spec 64 4097 _ mk_2_N_16 l (by omega) (by omega)
theorem hp_0 : ∀ l, 1 ≤ l → l < 8322 → pairX 0 l = true := by
  intro l h1 h2
  by_cases c_pc_0_0 : l < 1001
  · exact allR_spec 1 1000 _ pc_0_0 l (by omega) (by omega)
  by_cases c_pc_0_1 : l < 2001
  · exact allR_spec 1001 1000 _ pc_0_1 l (by omega) (by omega)
  by_cases c_pc_0_2 : l < 3001
  · exact allR_spec 2001 1000 _ pc_0_2 l (by omega) (by omega)
  by_cases c_pc_0_3 : l < 4001
  · exact allR_spec 3001 1000 _ pc_0_3 l (by omega) (by omega)
  by_cases c_pc_0_4 : l < 5001
  · exact allR_spec 4001 1000 _ pc_0_4 l (by omega) (by omega)
  by_cases c_pc_0_5 : l < 6001
  · exact allR_spec 5001 1000 _ pc_0_5 l (by omega) (by omega)
  by_cases c_pc_0_6 : l < 7001
  · exact allR_spec 6001 1000 _ pc_0_6 l (by omega) (by omega)
  by_cases c_pc_0_7 : l < 8001
  · exact allR_spec 7001 1000 _ pc_0_7 l (by omega) (by omega)
  exact allR_spec 8001 321 _ pc_0_8 l (by omega) (by omega)
theorem hp_N : ∀ l, 4162 ≤ l → l < 8322 → pairX N l = true := by
  intro l h1 h2
  by_cases c_pc_N_0 : l < 5162
  · exact allR_spec 4162 1000 _ pc_N_0 l (by omega) (by omega)
  by_cases c_pc_N_1 : l < 6162
  · exact allR_spec 5162 1000 _ pc_N_1 l (by omega) (by omega)
  by_cases c_pc_N_2 : l < 7162
  · exact allR_spec 6162 1000 _ pc_N_2 l (by omega) (by omega)
  by_cases c_pc_N_3 : l < 8162
  · exact allR_spec 7162 1000 _ pc_N_3 l (by omega) (by omega)
  exact allR_spec 8162 160 _ pc_N_4 l (by omega) (by omega)

theorem hmA0 : ∀ r, r < 3 → ∀ l, l < N → dot (pt l) (ent r 0) = 0 → maskLine r l = true := by
  intro r hr l hl hd
  have hl' : l < 4161 := hl
  have h3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases h3 with rfl | rfl | rfl
  · exact orm (hm_0_0 l (Nat.zero_le _) hl') hd
  · exact orm (hm_1_0 l (Nat.zero_le _) hl') hd
  · exact orm (hm_2_0 l (Nat.zero_le _) hl') hd
theorem hmAN : ∀ r, r < 3 → ∀ l, l < N → dot (pt l) (ent r N) = 0 → maskLine r l = true := by
  intro r hr l hl hd
  have hl' : l < 4161 := hl
  have h3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases h3 with rfl | rfl | rfl
  · exact orm (hm_0_N l (Nat.zero_le _) hl') hd
  · exact orm (hm_1_N l (Nat.zero_le _) hl') hd
  · exact orm (hm_2_N l (Nat.zero_le _) hl') hd

def PP (a b c : Nat) : Prop := ∃ r, r < 3 ∧ det3 (ent r a) (ent r b) (ent r c) ≠ 0
theorem T0 (b c : Nat) (hb : b < 2 * N) (hc : c < 2 * N) (h1 : b ≠ 0) (h2 : c ≠ 0) (h3 : c ≠ b) : PP 0 b c := by
  have hb' : b < 8322 := hb
  exact pairX_sound 0 b c (by decide) hb hc h2 h3 hmA0 (hp_0 b (by omega) hb')
theorem TN (b c : Nat) (hb0 : N ≤ b) (hb : b < 2 * N) (hc0 : N ≤ c) (hc : c < 2 * N) (h1 : b ≠ N) (h2 : c ≠ N) (h3 : c ≠ b) :
    PP N b c := by
  have hb' : b < 8322 := hb
  have hb0' : 4161 ≤ b := hb0
  have h1' : b ≠ 4161 := h1
  exact pairX_sound N b c (by decide) hb hc h2 h3 hmAN (hp_N b (by omega) hb')

theorem pi_facts (i : Nat) (hi : i < N) : piT i < N ∧ piI i < N ∧ piT (piI i) = i := by
  have h := allB_spec _ _ pi_b i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩
theorem orb_facts (k : Nat) (hk : k < N) : orb k < N ∧ opos k < N ∧ orb (opos k) = k := by
  have h := allB_spec _ _ orb_b k hk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩
theorem orb_step (k : Nat) (hk : k < N - 1) : piT (orb k) = orb (k + 1) := by
  have h := allB_spec _ _ orb_s k hk
  simpa using h
theorem sig_lt (c : Nat) (hc : c < 2 * N) : sig c < 2 * N := by
  by_cases h : c < N
  · have e : sig c = piT c := if_pos h
    have := (pi_facts c h).1
    omega
  · have e : sig c = N + piT (c - N) := if_neg h
    have := (pi_facts (c - N) (by omega)).1
    omega
theorem sigI_lt (c : Nat) (hc : c < 2 * N) : sigI c < 2 * N := by
  by_cases h : c < N
  · have e : sigI c = piI c := if_pos h
    have := (pi_facts c h).2.1
    omega
  · have e : sigI c = N + piI (c - N) := if_neg h
    have := (pi_facts (c - N) (by omega)).2.1
    omega
theorem sigI_ge (c : Nat) (hc : N ≤ c) : N ≤ sigI c := by
  have e : sigI c = N + piI (c - N) := if_neg (by omega)
  omega
theorem sig_sigI (c : Nat) (hc : c < 2 * N) : sig (sigI c) = c := by
  by_cases h : c < N
  · obtain ⟨_, h2, h3⟩ := pi_facts c h
    have e1 : sigI c = piI c := if_pos h
    have e2 : sig (piI c) = piT (piI c) := if_pos h2
    rw [e1, e2, h3]
  · have hc' : c - N < N := by omega
    obtain ⟨_, h2, h3⟩ := pi_facts (c - N) hc'
    have e1 : sigI c = N + piI (c - N) := if_neg h
    have e2 : sig (N + piI (c - N)) = N + piT (N + piI (c - N) - N) := if_neg (by omega)
    rw [e1, e2, show N + piI (c - N) - N = piI (c - N) by omega, h3]
    omega
theorem ent_sig (r c : Nat) (hr : r < 3) (hc : c < 2 * N) :
    ent r (sig c) = scale (Sc r c) (mul3 (Gr r) (ent r c)) ∧ Sc r c ≠ 0 := by
  have h := allB_spec _ _ (allB_spec _ _ ent_sig_b r hr) c hc
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  exact ⟨h.1, h.2⟩
theorem gD (r : Nat) (hr : r < 3) : det3 (mul3 (Gr r) (1, 0, 0)) (mul3 (Gr r) (0, 1, 0)) (mul3 (Gr r) (0, 0, 1)) ≠ 0
    ∧ (Gr r).1 < Q ∧ (Gr r).2.1 < Q ∧ (Gr r).2.2 < Q := by
  have h := allB_spec _ _ gD_b r hr
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
/-- invariance: covering of columns a, b, c passes to sig a, sig b, sig c -/
theorem inv_step (a b c : Nat) (ha : a < 2 * N) (hb : b < 2 * N) (hc : c < 2 * N) (h : PP a b c) :
    PP (sig a) (sig b) (sig c) := by
  obtain ⟨r, hr, hd⟩ := h
  refine ⟨r, hr, ?_⟩
  obtain ⟨ea, na⟩ := ent_sig r a hr ha
  obtain ⟨eb, nb⟩ := ent_sig r b hr hb
  obtain ⟨ec, nc⟩ := ent_sig r c hr hc
  obtain ⟨hD, g1, g2, g3⟩ := gD r hr
  rw [ea, eb, ec]
  exact det3_lin _ _ _ _ _ _ _ (gmul_lt _ _) (gmul_lt _ _) (gmul_lt _ _) na nb nc ⟨g1, g2, g3⟩
    (ent_lt r a hr ha) (ent_lt r b hr hb) (ent_lt r c hr hc) hD hd
theorem orbit_B (k : Nat) (hk : k < N) : ∀ b c, b < 2 * N → c < 2 * N → b ≠ orb k → c ≠ orb k → c ≠ b →
    PP (orb k) b c := by
  induction k with
  | zero =>
    intro b c hb hc h1 h2 h3
    rw [orb0] at h1 h2 ⊢
    exact T0 b c hb hc h1 h2 h3
  | succ k ih =>
    intro b c hb hc h1 h2 h3
    have hk' : k < N := by omega
    have hok := (orb_facts k hk').1
    have hs : sig (orb k) = orb (k + 1) := by
      have e : sig (orb k) = piT (orb k) := if_pos hok
      rw [e]; exact orb_step k (by omega)
    have hP := inv_step (orb k) (sigI b) (sigI c) (by omega) (sigI_lt b hb) (sigI_lt c hc)
      (ih hk' (sigI b) (sigI c) (sigI_lt b hb) (sigI_lt c hc)
        (fun e => h1 (by rw [← sig_sigI b hb, e, hs]))
        (fun e => h2 (by rw [← sig_sigI c hc, e, hs]))
        (fun e => h3 (by rw [← sig_sigI c hc, e, sig_sigI b hb])))
    rw [hs, sig_sigI b hb, sig_sigI c hc] at hP
    exact hP
theorem orbit_E (k : Nat) (hk : k < N) : ∀ b c, N ≤ b → b < 2 * N → N ≤ c → c < 2 * N → b ≠ N + orb k →
    c ≠ N + orb k → c ≠ b → PP (N + orb k) b c := by
  induction k with
  | zero =>
    intro b c hb0 hb hc0 hc h1 h2 h3
    simp only [orb0, Nat.add_zero] at h1 h2 ⊢
    exact TN b c hb0 hb hc0 hc h1 h2 h3
  | succ k ih =>
    intro b c hb0 hb hc0 hc h1 h2 h3
    have hk' : k < N := by omega
    have hok := (orb_facts k hk').1
    have hs : sig (N + orb k) = N + orb (k + 1) := by
      have e : sig (N + orb k) = N + piT (N + orb k - N) := if_neg (by omega)
      rw [e, show N + orb k - N = orb k by omega, orb_step k (by omega)]
    have hP := inv_step (N + orb k) (sigI b) (sigI c) (by omega) (sigI_lt b hb) (sigI_lt c hc)
      (ih hk' (sigI b) (sigI c) (sigI_ge b hb0) (sigI_lt b hb) (sigI_ge c hc0) (sigI_lt c hc)
        (fun e => h1 (by rw [← sig_sigI b hb, e, hs]))
        (fun e => h2 (by rw [← sig_sigI c hc, e, hs]))
        (fun e => h3 (by rw [← sig_sigI c hc, e, sig_sigI b hb])))
    rw [hs, sig_sigI b hb, sig_sigI c hc] at hP
    exact hP

/-- Theorem K at this q (same statement as the brute-force build), via invariance + 2 orbit representatives -/
theorem cphf_inv : ∀ c1 c2 c3, c1 < c2 → c2 < c3 → c3 < 2 * N → ∃ r, r < 3 ∧ det3 (ent r c1) (ent r c2) (ent r c3) ≠ 0 := by
  intro c1 c2 c3 h12 h23 h3
  by_cases h : c1 < N
  · obtain ⟨_, hp, ho⟩ := orb_facts c1 h
    have := orbit_B (opos c1) hp c2 c3 (by omega) h3 (by rw [ho]; omega) (by rw [ho]; omega) (by omega)
    rw [ho] at this
    exact this
  · have hi : c1 - N < N := by omega
    obtain ⟨_, hp, ho⟩ := orb_facts (c1 - N) hi
    have := orbit_E (opos (c1 - N)) hp c2 c3 (by omega) (by omega) (by omega) h3 (by rw [ho]; omega)
      (by rw [ho]; omega) (by omega)
    rw [ho, show N + (c1 - N) = c1 by omega] at this
    exact this
#print axioms cphf_inv

end
end TK64R
