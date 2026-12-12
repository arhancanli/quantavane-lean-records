import TK16R.Pts
import TK16R.M0
import TK16R.M1
import TK16R.M2
import TK16R.M3
import TK16R.M4
import TK16R.M5
import TK16R.M6
import TK16R.M7
import TK16R.M8
import TK16R.M9
import TK16R.M10
import TK16R.M11
import TK16R.M12
import TK16R.M13
import TK16R.M14
import TK16R.M15
import TK16R.M16
import TK16R.M17
import TK16R.M18
import TK16R.M19
import TK16R.M20
import TK16R.M21
import TK16R.M22
import TK16R.M23
import TK16R.M24
import TK16R.M25
import TK16R.P0
import TK16R.P1
import TK16R.P2
import TK16R.P3
import TK16R.P4
import TK16R.P5
import TK16R.P6
import TK16R.P7
import TK16R.P8
import TK16R.P9
import TK16R.P10
import TK16R.P11
import TK16R.P12
import TK16R.P13
import TK16R.P14
namespace TK16R
theorem hmask : ∀ r, r < 3 → ∀ l, l < N → maskLine r l = true := by
  intro r hr l hl
  have hN : N = 273 := rfl
  have key : ∀ r0 lo len, allB len (fun d => maskLine r0 (lo + d)) = true → lo ≤ l → l < lo + len → maskLine r0 l = true := by
    intro r0 lo len h h1 h2
    have h3 := allB_spec _ _ h (l - lo) (by omega)
    have e : lo + (l - lo) = l := by omega
    simp only [e] at h3
    exact h3
  have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr3 with rfl | rfl | rfl
  · by_cases h0 : l < 4
    · exact key 0 0 4 mask_0_0 (by omega) h0
    by_cases h1 : l < 8
    · exact key 0 4 4 mask_0_1 (by omega) h1
    by_cases h2 : l < 12
    · exact key 0 8 4 mask_0_2 (by omega) h2
    by_cases h3 : l < 16
    · exact key 0 12 4 mask_0_3 (by omega) h3
    by_cases h4 : l < 20
    · exact key 0 16 4 mask_0_4 (by omega) h4
    by_cases h5 : l < 24
    · exact key 0 20 4 mask_0_5 (by omega) h5
    by_cases h6 : l < 28
    · exact key 0 24 4 mask_0_6 (by omega) h6
    by_cases h7 : l < 32
    · exact key 0 28 4 mask_0_7 (by omega) h7
    by_cases h8 : l < 36
    · exact key 0 32 4 mask_0_8 (by omega) h8
    by_cases h9 : l < 40
    · exact key 0 36 4 mask_0_9 (by omega) h9
    by_cases h10 : l < 44
    · exact key 0 40 4 mask_0_10 (by omega) h10
    by_cases h11 : l < 48
    · exact key 0 44 4 mask_0_11 (by omega) h11
    by_cases h12 : l < 52
    · exact key 0 48 4 mask_0_12 (by omega) h12
    by_cases h13 : l < 56
    · exact key 0 52 4 mask_0_13 (by omega) h13
    by_cases h14 : l < 60
    · exact key 0 56 4 mask_0_14 (by omega) h14
    by_cases h15 : l < 64
    · exact key 0 60 4 mask_0_15 (by omega) h15
    by_cases h16 : l < 68
    · exact key 0 64 4 mask_0_16 (by omega) h16
    by_cases h17 : l < 72
    · exact key 0 68 4 mask_0_17 (by omega) h17
    by_cases h18 : l < 76
    · exact key 0 72 4 mask_0_18 (by omega) h18
    by_cases h19 : l < 80
    · exact key 0 76 4 mask_0_19 (by omega) h19
    by_cases h20 : l < 84
    · exact key 0 80 4 mask_0_20 (by omega) h20
    by_cases h21 : l < 88
    · exact key 0 84 4 mask_0_21 (by omega) h21
    by_cases h22 : l < 92
    · exact key 0 88 4 mask_0_22 (by omega) h22
    by_cases h23 : l < 96
    · exact key 0 92 4 mask_0_23 (by omega) h23
    by_cases h24 : l < 100
    · exact key 0 96 4 mask_0_24 (by omega) h24
    by_cases h25 : l < 104
    · exact key 0 100 4 mask_0_25 (by omega) h25
    by_cases h26 : l < 108
    · exact key 0 104 4 mask_0_26 (by omega) h26
    by_cases h27 : l < 112
    · exact key 0 108 4 mask_0_27 (by omega) h27
    by_cases h28 : l < 116
    · exact key 0 112 4 mask_0_28 (by omega) h28
    by_cases h29 : l < 120
    · exact key 0 116 4 mask_0_29 (by omega) h29
    by_cases h30 : l < 124
    · exact key 0 120 4 mask_0_30 (by omega) h30
    by_cases h31 : l < 128
    · exact key 0 124 4 mask_0_31 (by omega) h31
    by_cases h32 : l < 132
    · exact key 0 128 4 mask_0_32 (by omega) h32
    by_cases h33 : l < 136
    · exact key 0 132 4 mask_0_33 (by omega) h33
    by_cases h34 : l < 140
    · exact key 0 136 4 mask_0_34 (by omega) h34
    by_cases h35 : l < 144
    · exact key 0 140 4 mask_0_35 (by omega) h35
    by_cases h36 : l < 148
    · exact key 0 144 4 mask_0_36 (by omega) h36
    by_cases h37 : l < 152
    · exact key 0 148 4 mask_0_37 (by omega) h37
    by_cases h38 : l < 156
    · exact key 0 152 4 mask_0_38 (by omega) h38
    by_cases h39 : l < 160
    · exact key 0 156 4 mask_0_39 (by omega) h39
    by_cases h40 : l < 164
    · exact key 0 160 4 mask_0_40 (by omega) h40
    by_cases h41 : l < 168
    · exact key 0 164 4 mask_0_41 (by omega) h41
    by_cases h42 : l < 172
    · exact key 0 168 4 mask_0_42 (by omega) h42
    by_cases h43 : l < 176
    · exact key 0 172 4 mask_0_43 (by omega) h43
    by_cases h44 : l < 180
    · exact key 0 176 4 mask_0_44 (by omega) h44
    by_cases h45 : l < 184
    · exact key 0 180 4 mask_0_45 (by omega) h45
    by_cases h46 : l < 188
    · exact key 0 184 4 mask_0_46 (by omega) h46
    by_cases h47 : l < 192
    · exact key 0 188 4 mask_0_47 (by omega) h47
    by_cases h48 : l < 196
    · exact key 0 192 4 mask_0_48 (by omega) h48
    by_cases h49 : l < 200
    · exact key 0 196 4 mask_0_49 (by omega) h49
    by_cases h50 : l < 204
    · exact key 0 200 4 mask_0_50 (by omega) h50
    by_cases h51 : l < 208
    · exact key 0 204 4 mask_0_51 (by omega) h51
    by_cases h52 : l < 212
    · exact key 0 208 4 mask_0_52 (by omega) h52
    by_cases h53 : l < 216
    · exact key 0 212 4 mask_0_53 (by omega) h53
    by_cases h54 : l < 220
    · exact key 0 216 4 mask_0_54 (by omega) h54
    by_cases h55 : l < 224
    · exact key 0 220 4 mask_0_55 (by omega) h55
    by_cases h56 : l < 228
    · exact key 0 224 4 mask_0_56 (by omega) h56
    by_cases h57 : l < 232
    · exact key 0 228 4 mask_0_57 (by omega) h57
    by_cases h58 : l < 236
    · exact key 0 232 4 mask_0_58 (by omega) h58
    by_cases h59 : l < 240
    · exact key 0 236 4 mask_0_59 (by omega) h59
    by_cases h60 : l < 244
    · exact key 0 240 4 mask_0_60 (by omega) h60
    by_cases h61 : l < 248
    · exact key 0 244 4 mask_0_61 (by omega) h61
    by_cases h62 : l < 252
    · exact key 0 248 4 mask_0_62 (by omega) h62
    by_cases h63 : l < 256
    · exact key 0 252 4 mask_0_63 (by omega) h63
    by_cases h64 : l < 260
    · exact key 0 256 4 mask_0_64 (by omega) h64
    by_cases h65 : l < 264
    · exact key 0 260 4 mask_0_65 (by omega) h65
    by_cases h66 : l < 268
    · exact key 0 264 4 mask_0_66 (by omega) h66
    by_cases h67 : l < 272
    · exact key 0 268 4 mask_0_67 (by omega) h67
    exact key 0 272 1 mask_0_68 (by omega) (by omega)
  · by_cases h0 : l < 4
    · exact key 1 0 4 mask_1_0 (by omega) h0
    by_cases h1 : l < 8
    · exact key 1 4 4 mask_1_1 (by omega) h1
    by_cases h2 : l < 12
    · exact key 1 8 4 mask_1_2 (by omega) h2
    by_cases h3 : l < 16
    · exact key 1 12 4 mask_1_3 (by omega) h3
    by_cases h4 : l < 20
    · exact key 1 16 4 mask_1_4 (by omega) h4
    by_cases h5 : l < 24
    · exact key 1 20 4 mask_1_5 (by omega) h5
    by_cases h6 : l < 28
    · exact key 1 24 4 mask_1_6 (by omega) h6
    by_cases h7 : l < 32
    · exact key 1 28 4 mask_1_7 (by omega) h7
    by_cases h8 : l < 36
    · exact key 1 32 4 mask_1_8 (by omega) h8
    by_cases h9 : l < 40
    · exact key 1 36 4 mask_1_9 (by omega) h9
    by_cases h10 : l < 44
    · exact key 1 40 4 mask_1_10 (by omega) h10
    by_cases h11 : l < 48
    · exact key 1 44 4 mask_1_11 (by omega) h11
    by_cases h12 : l < 52
    · exact key 1 48 4 mask_1_12 (by omega) h12
    by_cases h13 : l < 56
    · exact key 1 52 4 mask_1_13 (by omega) h13
    by_cases h14 : l < 60
    · exact key 1 56 4 mask_1_14 (by omega) h14
    by_cases h15 : l < 64
    · exact key 1 60 4 mask_1_15 (by omega) h15
    by_cases h16 : l < 68
    · exact key 1 64 4 mask_1_16 (by omega) h16
    by_cases h17 : l < 72
    · exact key 1 68 4 mask_1_17 (by omega) h17
    by_cases h18 : l < 76
    · exact key 1 72 4 mask_1_18 (by omega) h18
    by_cases h19 : l < 80
    · exact key 1 76 4 mask_1_19 (by omega) h19
    by_cases h20 : l < 84
    · exact key 1 80 4 mask_1_20 (by omega) h20
    by_cases h21 : l < 88
    · exact key 1 84 4 mask_1_21 (by omega) h21
    by_cases h22 : l < 92
    · exact key 1 88 4 mask_1_22 (by omega) h22
    by_cases h23 : l < 96
    · exact key 1 92 4 mask_1_23 (by omega) h23
    by_cases h24 : l < 100
    · exact key 1 96 4 mask_1_24 (by omega) h24
    by_cases h25 : l < 104
    · exact key 1 100 4 mask_1_25 (by omega) h25
    by_cases h26 : l < 108
    · exact key 1 104 4 mask_1_26 (by omega) h26
    by_cases h27 : l < 112
    · exact key 1 108 4 mask_1_27 (by omega) h27
    by_cases h28 : l < 116
    · exact key 1 112 4 mask_1_28 (by omega) h28
    by_cases h29 : l < 120
    · exact key 1 116 4 mask_1_29 (by omega) h29
    by_cases h30 : l < 124
    · exact key 1 120 4 mask_1_30 (by omega) h30
    by_cases h31 : l < 128
    · exact key 1 124 4 mask_1_31 (by omega) h31
    by_cases h32 : l < 132
    · exact key 1 128 4 mask_1_32 (by omega) h32
    by_cases h33 : l < 136
    · exact key 1 132 4 mask_1_33 (by omega) h33
    by_cases h34 : l < 140
    · exact key 1 136 4 mask_1_34 (by omega) h34
    by_cases h35 : l < 144
    · exact key 1 140 4 mask_1_35 (by omega) h35
    by_cases h36 : l < 148
    · exact key 1 144 4 mask_1_36 (by omega) h36
    by_cases h37 : l < 152
    · exact key 1 148 4 mask_1_37 (by omega) h37
    by_cases h38 : l < 156
    · exact key 1 152 4 mask_1_38 (by omega) h38
    by_cases h39 : l < 160
    · exact key 1 156 4 mask_1_39 (by omega) h39
    by_cases h40 : l < 164
    · exact key 1 160 4 mask_1_40 (by omega) h40
    by_cases h41 : l < 168
    · exact key 1 164 4 mask_1_41 (by omega) h41
    by_cases h42 : l < 172
    · exact key 1 168 4 mask_1_42 (by omega) h42
    by_cases h43 : l < 176
    · exact key 1 172 4 mask_1_43 (by omega) h43
    by_cases h44 : l < 180
    · exact key 1 176 4 mask_1_44 (by omega) h44
    by_cases h45 : l < 184
    · exact key 1 180 4 mask_1_45 (by omega) h45
    by_cases h46 : l < 188
    · exact key 1 184 4 mask_1_46 (by omega) h46
    by_cases h47 : l < 192
    · exact key 1 188 4 mask_1_47 (by omega) h47
    by_cases h48 : l < 196
    · exact key 1 192 4 mask_1_48 (by omega) h48
    by_cases h49 : l < 200
    · exact key 1 196 4 mask_1_49 (by omega) h49
    by_cases h50 : l < 204
    · exact key 1 200 4 mask_1_50 (by omega) h50
    by_cases h51 : l < 208
    · exact key 1 204 4 mask_1_51 (by omega) h51
    by_cases h52 : l < 212
    · exact key 1 208 4 mask_1_52 (by omega) h52
    by_cases h53 : l < 216
    · exact key 1 212 4 mask_1_53 (by omega) h53
    by_cases h54 : l < 220
    · exact key 1 216 4 mask_1_54 (by omega) h54
    by_cases h55 : l < 224
    · exact key 1 220 4 mask_1_55 (by omega) h55
    by_cases h56 : l < 228
    · exact key 1 224 4 mask_1_56 (by omega) h56
    by_cases h57 : l < 232
    · exact key 1 228 4 mask_1_57 (by omega) h57
    by_cases h58 : l < 236
    · exact key 1 232 4 mask_1_58 (by omega) h58
    by_cases h59 : l < 240
    · exact key 1 236 4 mask_1_59 (by omega) h59
    by_cases h60 : l < 244
    · exact key 1 240 4 mask_1_60 (by omega) h60
    by_cases h61 : l < 248
    · exact key 1 244 4 mask_1_61 (by omega) h61
    by_cases h62 : l < 252
    · exact key 1 248 4 mask_1_62 (by omega) h62
    by_cases h63 : l < 256
    · exact key 1 252 4 mask_1_63 (by omega) h63
    by_cases h64 : l < 260
    · exact key 1 256 4 mask_1_64 (by omega) h64
    by_cases h65 : l < 264
    · exact key 1 260 4 mask_1_65 (by omega) h65
    by_cases h66 : l < 268
    · exact key 1 264 4 mask_1_66 (by omega) h66
    by_cases h67 : l < 272
    · exact key 1 268 4 mask_1_67 (by omega) h67
    exact key 1 272 1 mask_1_68 (by omega) (by omega)
  · by_cases h0 : l < 4
    · exact key 2 0 4 mask_2_0 (by omega) h0
    by_cases h1 : l < 8
    · exact key 2 4 4 mask_2_1 (by omega) h1
    by_cases h2 : l < 12
    · exact key 2 8 4 mask_2_2 (by omega) h2
    by_cases h3 : l < 16
    · exact key 2 12 4 mask_2_3 (by omega) h3
    by_cases h4 : l < 20
    · exact key 2 16 4 mask_2_4 (by omega) h4
    by_cases h5 : l < 24
    · exact key 2 20 4 mask_2_5 (by omega) h5
    by_cases h6 : l < 28
    · exact key 2 24 4 mask_2_6 (by omega) h6
    by_cases h7 : l < 32
    · exact key 2 28 4 mask_2_7 (by omega) h7
    by_cases h8 : l < 36
    · exact key 2 32 4 mask_2_8 (by omega) h8
    by_cases h9 : l < 40
    · exact key 2 36 4 mask_2_9 (by omega) h9
    by_cases h10 : l < 44
    · exact key 2 40 4 mask_2_10 (by omega) h10
    by_cases h11 : l < 48
    · exact key 2 44 4 mask_2_11 (by omega) h11
    by_cases h12 : l < 52
    · exact key 2 48 4 mask_2_12 (by omega) h12
    by_cases h13 : l < 56
    · exact key 2 52 4 mask_2_13 (by omega) h13
    by_cases h14 : l < 60
    · exact key 2 56 4 mask_2_14 (by omega) h14
    by_cases h15 : l < 64
    · exact key 2 60 4 mask_2_15 (by omega) h15
    by_cases h16 : l < 68
    · exact key 2 64 4 mask_2_16 (by omega) h16
    by_cases h17 : l < 72
    · exact key 2 68 4 mask_2_17 (by omega) h17
    by_cases h18 : l < 76
    · exact key 2 72 4 mask_2_18 (by omega) h18
    by_cases h19 : l < 80
    · exact key 2 76 4 mask_2_19 (by omega) h19
    by_cases h20 : l < 84
    · exact key 2 80 4 mask_2_20 (by omega) h20
    by_cases h21 : l < 88
    · exact key 2 84 4 mask_2_21 (by omega) h21
    by_cases h22 : l < 92
    · exact key 2 88 4 mask_2_22 (by omega) h22
    by_cases h23 : l < 96
    · exact key 2 92 4 mask_2_23 (by omega) h23
    by_cases h24 : l < 100
    · exact key 2 96 4 mask_2_24 (by omega) h24
    by_cases h25 : l < 104
    · exact key 2 100 4 mask_2_25 (by omega) h25
    by_cases h26 : l < 108
    · exact key 2 104 4 mask_2_26 (by omega) h26
    by_cases h27 : l < 112
    · exact key 2 108 4 mask_2_27 (by omega) h27
    by_cases h28 : l < 116
    · exact key 2 112 4 mask_2_28 (by omega) h28
    by_cases h29 : l < 120
    · exact key 2 116 4 mask_2_29 (by omega) h29
    by_cases h30 : l < 124
    · exact key 2 120 4 mask_2_30 (by omega) h30
    by_cases h31 : l < 128
    · exact key 2 124 4 mask_2_31 (by omega) h31
    by_cases h32 : l < 132
    · exact key 2 128 4 mask_2_32 (by omega) h32
    by_cases h33 : l < 136
    · exact key 2 132 4 mask_2_33 (by omega) h33
    by_cases h34 : l < 140
    · exact key 2 136 4 mask_2_34 (by omega) h34
    by_cases h35 : l < 144
    · exact key 2 140 4 mask_2_35 (by omega) h35
    by_cases h36 : l < 148
    · exact key 2 144 4 mask_2_36 (by omega) h36
    by_cases h37 : l < 152
    · exact key 2 148 4 mask_2_37 (by omega) h37
    by_cases h38 : l < 156
    · exact key 2 152 4 mask_2_38 (by omega) h38
    by_cases h39 : l < 160
    · exact key 2 156 4 mask_2_39 (by omega) h39
    by_cases h40 : l < 164
    · exact key 2 160 4 mask_2_40 (by omega) h40
    by_cases h41 : l < 168
    · exact key 2 164 4 mask_2_41 (by omega) h41
    by_cases h42 : l < 172
    · exact key 2 168 4 mask_2_42 (by omega) h42
    by_cases h43 : l < 176
    · exact key 2 172 4 mask_2_43 (by omega) h43
    by_cases h44 : l < 180
    · exact key 2 176 4 mask_2_44 (by omega) h44
    by_cases h45 : l < 184
    · exact key 2 180 4 mask_2_45 (by omega) h45
    by_cases h46 : l < 188
    · exact key 2 184 4 mask_2_46 (by omega) h46
    by_cases h47 : l < 192
    · exact key 2 188 4 mask_2_47 (by omega) h47
    by_cases h48 : l < 196
    · exact key 2 192 4 mask_2_48 (by omega) h48
    by_cases h49 : l < 200
    · exact key 2 196 4 mask_2_49 (by omega) h49
    by_cases h50 : l < 204
    · exact key 2 200 4 mask_2_50 (by omega) h50
    by_cases h51 : l < 208
    · exact key 2 204 4 mask_2_51 (by omega) h51
    by_cases h52 : l < 212
    · exact key 2 208 4 mask_2_52 (by omega) h52
    by_cases h53 : l < 216
    · exact key 2 212 4 mask_2_53 (by omega) h53
    by_cases h54 : l < 220
    · exact key 2 216 4 mask_2_54 (by omega) h54
    by_cases h55 : l < 224
    · exact key 2 220 4 mask_2_55 (by omega) h55
    by_cases h56 : l < 228
    · exact key 2 224 4 mask_2_56 (by omega) h56
    by_cases h57 : l < 232
    · exact key 2 228 4 mask_2_57 (by omega) h57
    by_cases h58 : l < 236
    · exact key 2 232 4 mask_2_58 (by omega) h58
    by_cases h59 : l < 240
    · exact key 2 236 4 mask_2_59 (by omega) h59
    by_cases h60 : l < 244
    · exact key 2 240 4 mask_2_60 (by omega) h60
    by_cases h61 : l < 248
    · exact key 2 244 4 mask_2_61 (by omega) h61
    by_cases h62 : l < 252
    · exact key 2 248 4 mask_2_62 (by omega) h62
    by_cases h63 : l < 256
    · exact key 2 252 4 mask_2_63 (by omega) h63
    by_cases h64 : l < 260
    · exact key 2 256 4 mask_2_64 (by omega) h64
    by_cases h65 : l < 264
    · exact key 2 260 4 mask_2_65 (by omega) h65
    by_cases h66 : l < 268
    · exact key 2 264 4 mask_2_66 (by omega) h66
    by_cases h67 : l < 272
    · exact key 2 268 4 mask_2_67 (by omega) h67
    exact key 2 272 1 mask_2_68 (by omega) (by omega)
theorem hrows : ∀ c1, c1 < 2 * N → rowOK c1 = true := by
  intro c1 hc
  have hN : N = 273 := rfl
  have key : ∀ lo len, allB len (fun d => rowOK (lo + d)) = true → lo ≤ c1 → c1 < lo + len → rowOK c1 = true := by
    intro lo len h h1 h2
    have h3 := allB_spec _ _ h (c1 - lo) (by omega)
    have e : lo + (c1 - lo) = c1 := by omega
    simp only [e] at h3
    exact h3
  by_cases h0 : c1 < 2
  · exact key 0 2 rows_0 (by omega) h0
  by_cases h1 : c1 < 4
  · exact key 2 2 rows_1 (by omega) h1
  by_cases h2 : c1 < 6
  · exact key 4 2 rows_2 (by omega) h2
  by_cases h3 : c1 < 8
  · exact key 6 2 rows_3 (by omega) h3
  by_cases h4 : c1 < 10
  · exact key 8 2 rows_4 (by omega) h4
  by_cases h5 : c1 < 12
  · exact key 10 2 rows_5 (by omega) h5
  by_cases h6 : c1 < 14
  · exact key 12 2 rows_6 (by omega) h6
  by_cases h7 : c1 < 16
  · exact key 14 2 rows_7 (by omega) h7
  by_cases h8 : c1 < 18
  · exact key 16 2 rows_8 (by omega) h8
  by_cases h9 : c1 < 20
  · exact key 18 2 rows_9 (by omega) h9
  by_cases h10 : c1 < 22
  · exact key 20 2 rows_10 (by omega) h10
  by_cases h11 : c1 < 24
  · exact key 22 2 rows_11 (by omega) h11
  by_cases h12 : c1 < 26
  · exact key 24 2 rows_12 (by omega) h12
  by_cases h13 : c1 < 28
  · exact key 26 2 rows_13 (by omega) h13
  by_cases h14 : c1 < 30
  · exact key 28 2 rows_14 (by omega) h14
  by_cases h15 : c1 < 32
  · exact key 30 2 rows_15 (by omega) h15
  by_cases h16 : c1 < 34
  · exact key 32 2 rows_16 (by omega) h16
  by_cases h17 : c1 < 36
  · exact key 34 2 rows_17 (by omega) h17
  by_cases h18 : c1 < 38
  · exact key 36 2 rows_18 (by omega) h18
  by_cases h19 : c1 < 40
  · exact key 38 2 rows_19 (by omega) h19
  by_cases h20 : c1 < 42
  · exact key 40 2 rows_20 (by omega) h20
  by_cases h21 : c1 < 44
  · exact key 42 2 rows_21 (by omega) h21
  by_cases h22 : c1 < 47
  · exact key 44 3 rows_22 (by omega) h22
  by_cases h23 : c1 < 50
  · exact key 47 3 rows_23 (by omega) h23
  by_cases h24 : c1 < 53
  · exact key 50 3 rows_24 (by omega) h24
  by_cases h25 : c1 < 56
  · exact key 53 3 rows_25 (by omega) h25
  by_cases h26 : c1 < 59
  · exact key 56 3 rows_26 (by omega) h26
  by_cases h27 : c1 < 62
  · exact key 59 3 rows_27 (by omega) h27
  by_cases h28 : c1 < 65
  · exact key 62 3 rows_28 (by omega) h28
  by_cases h29 : c1 < 68
  · exact key 65 3 rows_29 (by omega) h29
  by_cases h30 : c1 < 71
  · exact key 68 3 rows_30 (by omega) h30
  by_cases h31 : c1 < 74
  · exact key 71 3 rows_31 (by omega) h31
  by_cases h32 : c1 < 77
  · exact key 74 3 rows_32 (by omega) h32
  by_cases h33 : c1 < 80
  · exact key 77 3 rows_33 (by omega) h33
  by_cases h34 : c1 < 83
  · exact key 80 3 rows_34 (by omega) h34
  by_cases h35 : c1 < 86
  · exact key 83 3 rows_35 (by omega) h35
  by_cases h36 : c1 < 89
  · exact key 86 3 rows_36 (by omega) h36
  by_cases h37 : c1 < 92
  · exact key 89 3 rows_37 (by omega) h37
  by_cases h38 : c1 < 95
  · exact key 92 3 rows_38 (by omega) h38
  by_cases h39 : c1 < 98
  · exact key 95 3 rows_39 (by omega) h39
  by_cases h40 : c1 < 101
  · exact key 98 3 rows_40 (by omega) h40
  by_cases h41 : c1 < 104
  · exact key 101 3 rows_41 (by omega) h41
  by_cases h42 : c1 < 107
  · exact key 104 3 rows_42 (by omega) h42
  by_cases h43 : c1 < 110
  · exact key 107 3 rows_43 (by omega) h43
  by_cases h44 : c1 < 113
  · exact key 110 3 rows_44 (by omega) h44
  by_cases h45 : c1 < 116
  · exact key 113 3 rows_45 (by omega) h45
  by_cases h46 : c1 < 119
  · exact key 116 3 rows_46 (by omega) h46
  by_cases h47 : c1 < 122
  · exact key 119 3 rows_47 (by omega) h47
  by_cases h48 : c1 < 125
  · exact key 122 3 rows_48 (by omega) h48
  by_cases h49 : c1 < 128
  · exact key 125 3 rows_49 (by omega) h49
  by_cases h50 : c1 < 131
  · exact key 128 3 rows_50 (by omega) h50
  by_cases h51 : c1 < 134
  · exact key 131 3 rows_51 (by omega) h51
  by_cases h52 : c1 < 137
  · exact key 134 3 rows_52 (by omega) h52
  by_cases h53 : c1 < 140
  · exact key 137 3 rows_53 (by omega) h53
  by_cases h54 : c1 < 143
  · exact key 140 3 rows_54 (by omega) h54
  by_cases h55 : c1 < 146
  · exact key 143 3 rows_55 (by omega) h55
  by_cases h56 : c1 < 149
  · exact key 146 3 rows_56 (by omega) h56
  by_cases h57 : c1 < 152
  · exact key 149 3 rows_57 (by omega) h57
  by_cases h58 : c1 < 155
  · exact key 152 3 rows_58 (by omega) h58
  by_cases h59 : c1 < 158
  · exact key 155 3 rows_59 (by omega) h59
  by_cases h60 : c1 < 161
  · exact key 158 3 rows_60 (by omega) h60
  by_cases h61 : c1 < 164
  · exact key 161 3 rows_61 (by omega) h61
  by_cases h62 : c1 < 167
  · exact key 164 3 rows_62 (by omega) h62
  by_cases h63 : c1 < 170
  · exact key 167 3 rows_63 (by omega) h63
  by_cases h64 : c1 < 174
  · exact key 170 4 rows_64 (by omega) h64
  by_cases h65 : c1 < 178
  · exact key 174 4 rows_65 (by omega) h65
  by_cases h66 : c1 < 182
  · exact key 178 4 rows_66 (by omega) h66
  by_cases h67 : c1 < 186
  · exact key 182 4 rows_67 (by omega) h67
  by_cases h68 : c1 < 190
  · exact key 186 4 rows_68 (by omega) h68
  by_cases h69 : c1 < 194
  · exact key 190 4 rows_69 (by omega) h69
  by_cases h70 : c1 < 198
  · exact key 194 4 rows_70 (by omega) h70
  by_cases h71 : c1 < 202
  · exact key 198 4 rows_71 (by omega) h71
  by_cases h72 : c1 < 206
  · exact key 202 4 rows_72 (by omega) h72
  by_cases h73 : c1 < 210
  · exact key 206 4 rows_73 (by omega) h73
  by_cases h74 : c1 < 214
  · exact key 210 4 rows_74 (by omega) h74
  by_cases h75 : c1 < 218
  · exact key 214 4 rows_75 (by omega) h75
  by_cases h76 : c1 < 222
  · exact key 218 4 rows_76 (by omega) h76
  by_cases h77 : c1 < 226
  · exact key 222 4 rows_77 (by omega) h77
  by_cases h78 : c1 < 230
  · exact key 226 4 rows_78 (by omega) h78
  by_cases h79 : c1 < 234
  · exact key 230 4 rows_79 (by omega) h79
  by_cases h80 : c1 < 238
  · exact key 234 4 rows_80 (by omega) h80
  by_cases h81 : c1 < 242
  · exact key 238 4 rows_81 (by omega) h81
  by_cases h82 : c1 < 246
  · exact key 242 4 rows_82 (by omega) h82
  by_cases h83 : c1 < 251
  · exact key 246 5 rows_83 (by omega) h83
  by_cases h84 : c1 < 256
  · exact key 251 5 rows_84 (by omega) h84
  by_cases h85 : c1 < 261
  · exact key 256 5 rows_85 (by omega) h85
  by_cases h86 : c1 < 266
  · exact key 261 5 rows_86 (by omega) h86
  by_cases h87 : c1 < 271
  · exact key 266 5 rows_87 (by omega) h87
  by_cases h88 : c1 < 276
  · exact key 271 5 rows_88 (by omega) h88
  by_cases h89 : c1 < 281
  · exact key 276 5 rows_89 (by omega) h89
  by_cases h90 : c1 < 286
  · exact key 281 5 rows_90 (by omega) h90
  by_cases h91 : c1 < 291
  · exact key 286 5 rows_91 (by omega) h91
  by_cases h92 : c1 < 296
  · exact key 291 5 rows_92 (by omega) h92
  by_cases h93 : c1 < 302
  · exact key 296 6 rows_93 (by omega) h93
  by_cases h94 : c1 < 308
  · exact key 302 6 rows_94 (by omega) h94
  by_cases h95 : c1 < 314
  · exact key 308 6 rows_95 (by omega) h95
  by_cases h96 : c1 < 320
  · exact key 314 6 rows_96 (by omega) h96
  by_cases h97 : c1 < 326
  · exact key 320 6 rows_97 (by omega) h97
  by_cases h98 : c1 < 332
  · exact key 326 6 rows_98 (by omega) h98
  by_cases h99 : c1 < 339
  · exact key 332 7 rows_99 (by omega) h99
  by_cases h100 : c1 < 346
  · exact key 339 7 rows_100 (by omega) h100
  by_cases h101 : c1 < 353
  · exact key 346 7 rows_101 (by omega) h101
  by_cases h102 : c1 < 360
  · exact key 353 7 rows_102 (by omega) h102
  by_cases h103 : c1 < 368
  · exact key 360 8 rows_103 (by omega) h103
  by_cases h104 : c1 < 376
  · exact key 368 8 rows_104 (by omega) h104
  by_cases h105 : c1 < 385
  · exact key 376 9 rows_105 (by omega) h105
  by_cases h106 : c1 < 394
  · exact key 385 9 rows_106 (by omega) h106
  by_cases h107 : c1 < 404
  · exact key 394 10 rows_107 (by omega) h107
  by_cases h108 : c1 < 415
  · exact key 404 11 rows_108 (by omega) h108
  by_cases h109 : c1 < 427
  · exact key 415 12 rows_109 (by omega) h109
  by_cases h110 : c1 < 440
  · exact key 427 13 rows_110 (by omega) h110
  by_cases h111 : c1 < 455
  · exact key 440 15 rows_111 (by omega) h111
  by_cases h112 : c1 < 473
  · exact key 455 18 rows_112 (by omega) h112
  by_cases h113 : c1 < 498
  · exact key 473 25 rows_113 (by omega) h113
  exact key 498 48 rows_114 (by omega) (by omega)

/-- THEOREM K at q = 16: the 3 x 546 array is a CPHF(3; 546, 16, 3) -/
theorem cphf : ∀ c1 c2 c3, c1 < c2 → c2 < c3 → c3 < 2 * N → ∃ r, r < 3 ∧ det3 (ent r c1) (ent r c2) (ent r c3) ≠ 0 :=
  cphf_of_rows hmask hrows
#print axioms cphf
end TK16R
