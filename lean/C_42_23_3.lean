import Eleven

def D_42_23 : List Tree := [readTree (include_str "../certs/42_23_d1.cert"), readTree (include_str "../certs/42_23_d2.cert"), readTree (include_str "../certs/42_23_d3.cert"), readTree (include_str "../certs/42_23_d4.cert"), readTree (include_str "../certs/42_23_d5.cert")]
def M_42_23 : List Tree := [readTree (include_str "../certs/42_23_m1.cert"), readTree (include_str "../certs/42_23_m2.cert"), readTree (include_str "../certs/42_23_m3.cert"), readTree (include_str "../certs/42_23_m4.cert"), readTree (include_str "../certs/42_23_m5.cert")]

theorem cert_42_23 : certOK 42 23 D_42_23 M_42_23 = true := by native_decide

theorem lower_42_23 : ∀ blocks, IsCovering 42 23 blocks → 12 ≤ blocks.length :=
  twelve_le cert_42_23

/-- A covering with 12 blocks (points numbered from 0). -/
def blocks_42_23 : List (List Nat) :=
  [[0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 38, 39, 40, 41],
   [0, 1, 5, 6, 7, 8, 9, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 37, 40, 41],
   [0, 1, 2, 3, 4, 6, 7, 8, 9, 17, 18, 21, 22, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39],
   [2, 3, 4, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 32, 33, 34, 35, 36, 39],
   [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 24, 26, 27, 28, 29, 30, 31, 37, 38],
   [5, 10, 11, 12, 16, 17, 18, 19, 20, 21, 23, 25, 29, 30, 31, 32, 33, 34, 35, 36, 38, 40, 41],
   [0, 1, 2, 3, 4, 5, 10, 11, 12, 15, 19, 20, 22, 25, 26, 27, 28, 29, 30, 31, 38, 39, 40],
   [0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 20, 22, 24, 25, 32, 33, 34, 35, 36, 37, 38],
   [0, 1, 5, 13, 14, 15, 16, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 40, 41],
   [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41],
   [2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 23, 26, 27, 28, 32, 33, 34, 35, 36, 37, 38, 39, 41],
   [2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 16, 19, 20, 23, 24, 25, 29, 30, 31, 37, 39, 40, 41]]

theorem C_42_23_3 : CoveringNumber 42 23 12 :=
  ⟨⟨blocks_42_23, coveringOK_sound (by decide +kernel), by decide⟩, lower_42_23⟩

#print axioms C_42_23_3
