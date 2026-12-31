import Eleven

def D_25_14 : List Tree := [readTree (include_str "../certs/25_14_d1.cert"), readTree (include_str "../certs/25_14_d2.cert"), readTree (include_str "../certs/25_14_d3.cert"), readTree (include_str "../certs/25_14_d4.cert"), readTree (include_str "../certs/25_14_d5.cert")]
def M_25_14 : List Tree := [readTree (include_str "../certs/25_14_m1.cert"), readTree (include_str "../certs/25_14_m2.cert"), readTree (include_str "../certs/25_14_m3.cert"), readTree (include_str "../certs/25_14_m4.cert"), readTree (include_str "../certs/25_14_m5.cert")]

theorem cert_25_14 : certOK 25 14 D_25_14 M_25_14 = true := by native_decide

theorem lower_25_14 : ∀ blocks, IsCovering 25 14 blocks → 12 ≤ blocks.length :=
  twelve_le cert_25_14

/-- A covering with 12 blocks (points numbered from 0). -/
def blocks_25_14 : List (List Nat) :=
  [[0, 1, 2, 3, 7, 9, 10, 11, 13, 15, 20, 21, 22, 23],
   [0, 1, 2, 4, 8, 9, 10, 11, 14, 16, 18, 21, 22, 23],
   [0, 1, 2, 5, 6, 9, 10, 11, 12, 17, 19, 21, 22, 23],
   [1, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 20, 21],
   [2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 16, 18, 22],
   [0, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 17, 19, 23],
   [1, 2, 4, 7, 8, 9, 10, 13, 14, 17, 19, 21, 22, 24],
   [0, 2, 5, 6, 8, 10, 11, 12, 14, 15, 20, 22, 23, 24],
   [0, 1, 3, 6, 7, 9, 11, 12, 13, 16, 18, 21, 23, 24],
   [2, 3, 4, 6, 10, 12, 15, 16, 17, 18, 19, 20, 22, 24],
   [0, 4, 5, 7, 11, 13, 15, 16, 17, 18, 19, 20, 23, 24],
   [1, 3, 5, 8, 9, 14, 15, 16, 17, 18, 19, 20, 21, 24]]

theorem C_25_14_3 : CoveringNumber 25 14 12 :=
  ⟨⟨blocks_25_14, coveringOK_sound (by decide +kernel), by decide⟩, lower_25_14⟩

#print axioms C_25_14_3
