import Eleven

def D_29_16 : List Tree := [readTree (include_str "../certs/29_16_d1.cert"), readTree (include_str "../certs/29_16_d2.cert"), readTree (include_str "../certs/29_16_d3.cert"), readTree (include_str "../certs/29_16_d4.cert"), readTree (include_str "../certs/29_16_d5.cert")]
def M_29_16 : List Tree := [readTree (include_str "../certs/29_16_m1.cert"), readTree (include_str "../certs/29_16_m2.cert"), readTree (include_str "../certs/29_16_m3.cert"), readTree (include_str "../certs/29_16_m4.cert"), readTree (include_str "../certs/29_16_m5.cert")]

theorem cert_29_16 : certOK 29 16 D_29_16 M_29_16 = true := by native_decide

theorem lower_29_16 : ∀ blocks, IsCovering 29 16 blocks → 12 ≤ blocks.length :=
  twelve_le cert_29_16

/-- A covering with 12 blocks (points numbered from 0). -/
def blocks_29_16 : List (List Nat) :=
  [[0, 6, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 24, 28],
   [1, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 21, 26, 28],
   [2, 3, 4, 5, 7, 10, 11, 12, 13, 14, 22, 23, 24, 25, 26, 27],
   [0, 1, 2, 3, 6, 8, 9, 10, 11, 15, 16, 17, 22, 23, 24, 27],
   [2, 3, 6, 7, 8, 9, 10, 11, 15, 18, 19, 20, 21, 25, 27, 28],
   [0, 1, 4, 5, 6, 7, 9, 10, 11, 16, 17, 18, 19, 20, 25, 26],
   [1, 7, 8, 9, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 24, 25],
   [0, 1, 2, 3, 6, 7, 9, 12, 13, 14, 16, 17, 21, 25, 27, 28],
   [0, 2, 3, 4, 5, 8, 12, 13, 14, 15, 16, 18, 19, 20, 26, 27],
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 26, 27, 28],
   [0, 4, 5, 6, 7, 8, 9, 15, 16, 21, 22, 23, 24, 25, 26, 28],
   [1, 2, 3, 4, 5, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28]]

theorem C_29_16_3 : CoveringNumber 29 16 12 :=
  ⟨⟨blocks_29_16, coveringOK_sound (by decide +kernel), by decide⟩, lower_29_16⟩

#print axioms C_29_16_3
