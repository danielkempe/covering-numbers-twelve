import Eleven

def D_40_22 : List Tree := [readTree (include_str "../certs/40_22_d1.cert"), readTree (include_str "../certs/40_22_d2.cert"), readTree (include_str "../certs/40_22_d3.cert"), readTree (include_str "../certs/40_22_d4.cert"), readTree (include_str "../certs/40_22_d5.cert")]
def M_40_22 : List Tree := [readTree (include_str "../certs/40_22_m1.cert"), readTree (include_str "../certs/40_22_m2.cert"), readTree (include_str "../certs/40_22_m3.cert"), readTree (include_str "../certs/40_22_m4.cert"), readTree (include_str "../certs/40_22_m5.cert")]

theorem cert_40_22 : certOK 40 22 D_40_22 M_40_22 = true := by native_decide

theorem lower_40_22 : ∀ blocks, IsCovering 40 22 blocks → 12 ≤ blocks.length :=
  twelve_le cert_40_22

/-- A covering with 12 blocks (points numbered from 0). -/
def blocks_40_22 : List (List Nat) :=
  [[0, 1, 7, 8, 9, 10, 11, 12, 13, 14, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 39],
   [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 24, 30, 31, 32, 37, 38, 39],
   [2, 3, 7, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 31, 39],
   [0, 1, 2, 3, 7, 8, 11, 12, 15, 16, 17, 18, 19, 24, 25, 33, 34, 35, 36, 37, 38, 39],
   [4, 5, 6, 11, 12, 20, 21, 22, 23, 24, 26, 27, 28, 29, 32, 33, 34, 35, 36, 37, 38, 39],
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 20, 21, 22, 23, 25, 32, 39],
   [0, 1, 4, 5, 6, 13, 16, 17, 18, 19, 20, 21, 22, 23, 25, 30, 31, 32, 33, 34, 35, 36],
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 15, 24, 25, 26, 27, 28, 29, 30, 31, 32, 37, 38],
   [2, 3, 7, 8, 9, 10, 13, 14, 15, 20, 21, 22, 23, 24, 30, 31, 33, 34, 35, 36, 37, 38],
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39],
   [0, 1, 8, 9, 10, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 37, 38],
   [2, 3, 4, 5, 6, 9, 10, 14, 15, 16, 17, 18, 19, 26, 27, 28, 29, 32, 33, 34, 35, 36]]

theorem C_40_22_3 : CoveringNumber 40 22 12 :=
  ⟨⟨blocks_40_22, coveringOK_sound (by decide +kernel), by decide⟩, lower_40_22⟩

#print axioms C_40_22_3
