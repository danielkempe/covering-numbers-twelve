import Eleven

def D_36_20 : List Tree := [readTree (include_str "../certs/36_20_d1.cert"), readTree (include_str "../certs/36_20_d2.cert"), readTree (include_str "../certs/36_20_d3.cert"), readTree (include_str "../certs/36_20_d4.cert"), readTree (include_str "../certs/36_20_d5.cert")]
def M_36_20 : List Tree := [readTree (include_str "../certs/36_20_m1.cert"), readTree (include_str "../certs/36_20_m2.cert"), readTree (include_str "../certs/36_20_m3.cert"), readTree (include_str "../certs/36_20_m4.cert"), readTree (include_str "../certs/36_20_m5.cert")]

theorem cert_36_20 : certOK 36 20 D_36_20 M_36_20 = true := by native_decide

theorem lower_36_20 : ∀ blocks, IsCovering 36 20 blocks → 12 ≤ blocks.length :=
  twelve_le cert_36_20

/-- A covering with 12 blocks (points numbered from 0). -/
def blocks_36_20 : List (List Nat) :=
  [[2, 4, 7, 9, 10, 11, 12, 13, 14, 16, 19, 21, 22, 23, 24, 25, 26, 27, 31, 33],
   [0, 5, 8, 9, 10, 11, 12, 13, 14, 17, 20, 21, 22, 23, 24, 25, 26, 28, 32, 34],
   [1, 3, 6, 9, 10, 11, 12, 13, 14, 15, 18, 21, 22, 23, 24, 25, 26, 29, 30, 35],
   [2, 3, 5, 6, 7, 8, 10, 14, 15, 16, 17, 19, 20, 23, 24, 27, 30, 31, 32, 33],
   [0, 3, 4, 6, 7, 8, 11, 12, 15, 16, 17, 18, 20, 21, 25, 28, 30, 31, 32, 34],
   [1, 4, 5, 6, 7, 8, 9, 13, 15, 16, 17, 18, 19, 22, 26, 29, 30, 31, 32, 35],
   [0, 2, 3, 4, 5, 7, 8, 9, 13, 15, 17, 20, 22, 26, 27, 28, 30, 32, 33, 34],
   [0, 1, 3, 4, 5, 6, 8, 10, 14, 15, 16, 18, 23, 24, 28, 29, 30, 31, 34, 35],
   [1, 2, 3, 4, 5, 6, 7, 11, 12, 16, 17, 19, 21, 25, 27, 29, 31, 32, 33, 35],
   [0, 1, 2, 5, 8, 11, 12, 15, 18, 19, 20, 21, 25, 27, 28, 29, 30, 33, 34, 35],
   [0, 1, 2, 3, 6, 9, 13, 16, 18, 19, 20, 22, 26, 27, 28, 29, 31, 33, 34, 35],
   [0, 1, 2, 4, 7, 10, 14, 17, 18, 19, 20, 23, 24, 27, 28, 29, 32, 33, 34, 35]]

theorem C_36_20_3 : CoveringNumber 36 20 12 :=
  ⟨⟨blocks_36_20, coveringOK_sound (by decide +kernel), by decide⟩, lower_36_20⟩

#print axioms C_36_20_3
