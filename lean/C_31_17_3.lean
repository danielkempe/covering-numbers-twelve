import Eleven

def D_31_17 : List Tree := [readTree (include_str "../certs/31_17_d1.cert"), readTree (include_str "../certs/31_17_d2.cert"), readTree (include_str "../certs/31_17_d3.cert"), readTree (include_str "../certs/31_17_d4.cert"), readTree (include_str "../certs/31_17_d5.cert")]
def M_31_17 : List Tree := [readTree (include_str "../certs/31_17_m1.cert"), readTree (include_str "../certs/31_17_m2.cert"), readTree (include_str "../certs/31_17_m3.cert"), readTree (include_str "../certs/31_17_m4.cert"), readTree (include_str "../certs/31_17_m5.cert")]

theorem cert_31_17 : certOK 31 17 D_31_17 M_31_17 = true := by native_decide

theorem lower_31_17 : ∀ blocks, IsCovering 31 17 blocks → 12 ≤ blocks.length :=
  twelve_le cert_31_17

/-- A covering with 12 blocks (points numbered from 0). -/
def blocks_31_17 : List (List Nat) :=
  [[0, 1, 8, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29, 30],
   [0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 29],
   [0, 4, 5, 6, 7, 9, 10, 15, 17, 18, 19, 24, 25, 26, 27, 28, 30],
   [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 15, 16, 20, 21, 27, 28, 30],
   [2, 3, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 27, 28, 29, 30],
   [0, 1, 2, 3, 7, 9, 10, 13, 14, 15, 16, 20, 21, 24, 25, 26, 29],
   [1, 4, 5, 6, 9, 10, 11, 12, 13, 14, 24, 25, 26, 27, 28, 29, 30],
   [0, 1, 2, 3, 8, 11, 12, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26],
   [4, 5, 6, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 24, 25, 26, 29],
   [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 18, 19, 20, 21, 22, 23],
   [2, 3, 4, 5, 6, 8, 13, 14, 22, 23, 24, 25, 26, 27, 28, 29, 30],
   [7, 8, 9, 10, 11, 12, 16, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30]]

theorem C_31_17_3 : CoveringNumber 31 17 12 :=
  ⟨⟨blocks_31_17, coveringOK_sound (by decide +kernel), by decide⟩, lower_31_17⟩

#print axioms C_31_17_3
