import Engine

/-!
# Eleven blocks are not enough

`blocks` is a (v,k,3) covering when every block has k different points below v, and any three
points lie together in some block. `no_eleven` shows that a certificate accepted by the
checker rules out coverings with 11 blocks.
-/

def IsCovering (v k : Nat) (blocks : List (List Nat)) : Prop :=
  (∀ B ∈ blocks, B.length = k ∧ B.Nodup ∧ ∀ x ∈ B, x < v) ∧
  (∀ x y z, x < y → y < z → z < v → ∃ B ∈ blocks, x ∈ B ∧ y ∈ B ∧ z ∈ B)

/-- C(v,k,3) = n: some covering has n blocks and none has fewer. -/
def CoveringNumber (v k n : Nat) : Prop :=
  (∃ blocks, IsCovering v k blocks ∧ blocks.length = n) ∧
  ∀ blocks, IsCovering v k blocks → n ≤ blocks.length

abbrev has (B : List Nat) (p : Nat) : Bool := decide (p ∈ B)

/-- `D` holds the trees for the minimum degree (degrees 1 to 5 are impossible), `M` those for
two points of degree 6 that share as few blocks as possible (1 to 5 of them). -/
def certOK (v k : Nat) (D M : List Tree) : Bool :=
  decide (12 * k < 7 * v) && decide (3 ≤ v)
  && (List.range 5).all (fun i => check false 1 0 (D.getD i default) (start (i + 1) (k - 1) (v - 1) 1))
  && (List.range 5).all (fun i => check true 6 (i + 1) (M.getD i default)
      (place true 6 (i + 1) (place true 6 (i + 1) (start 11 k v 6) [6]) [i + 1, 5 - i]))

theorem count_eq_le_one (b : Nat) : ∀ R : List Nat, R.Nodup → (R.countP fun q => decide (q = b)) ≤ 1
  | [], _ => by simp
  | a :: R, h => by
    have h' := List.nodup_cons.1 h
    have ih := count_eq_le_one b R h'.2
    rw [List.countP_cons]
    by_cases e : a = b
    · subst e
      have : (R.countP fun q => decide (q = a)) = 0 :=
        List.countP_eq_zero.2 fun q hq => by simp; rintro rfl; exact h'.1 hq
      simp [this]
    · simp [e]; exact ih

theorem count_mem_le (R : List Nat) (hR : R.Nodup) : ∀ B : List Nat, (R.countP fun q => has B q) ≤ B.length
  | [] => by simp [has]
  | b :: B => by
    have ih := count_mem_le R hR B
    have h1 := count_eq_le_one b R hR
    have : ∀ S : List Nat, (S.countP fun q => has (b :: B) q)
        ≤ (S.countP fun q => decide (q = b)) + S.countP fun q => has B q := by
      intro S
      induction S with
      | nil => simp
      | cons a S ihS =>
        simp only [List.countP_cons]
        by_cases e1 : a = b <;> by_cases e2 : a ∈ B <;> simp [has, e1, e2] at ihS ⊢ <;> omega
    have := this R
    simp only [List.length_cons]
    omega

theorem seven_le (f : Nat → Nat) : ∀ R : List Nat, (∀ q ∈ R, 6 ≤ f q) →
    7 * R.length ≤ (R.map f).sum + R.countP fun q => decide (f q = 6)
  | [], _ => by simp
  | a :: R, h => by
    have ih := seven_le f R fun q hq => h q (by simp [hq])
    have ha := h a (by simp)
    simp only [List.length_cons, List.map_cons, List.sum_cons, List.countP_cons]
    by_cases e : f a = 6 <;> simp [e] <;> omega

theorem both_of_count {β : Type} (p q : β → Bool) : ∀ S : List β,
    S.countP p ≤ (S.countP fun B => p B && q B) → ∀ B ∈ S, p B = true → q B = true
  | [], _, B, hB, _ => by cases hB
  | a :: S, h, B, hB, hp => by
    have le : (S.countP fun B => p B && q B) ≤ S.countP p :=
      List.countP_mono_left fun x _ hx => by simp at hx; exact hx.1
    simp only [List.countP_cons] at h
    cases hpa : p a <;> cases hqa : q a <;> simp [hpa, hqa] at h
    · rcases List.mem_cons.1 hB with rfl | hB'
      · simp [hpa] at hp
      · exact both_of_count p q S h B hB' hp
    · rcases List.mem_cons.1 hB with rfl | hB'
      · exact hqa
      · exact both_of_count p q S h B hB' hp
    · omega
    · rcases List.mem_cons.1 hB with rfl | hB'
      · exact hqa
      · exact both_of_count p q S h B hB' hp

theorem least (P : Nat → Prop) : ∀ n, (∃ j, j ≤ n ∧ P j) → ∃ m, m ≤ n ∧ P m ∧ ∀ i, i < m → ¬ P i := by
  intro n
  induction n with
  | zero =>
    rintro ⟨j, hj, hP⟩
    obtain rfl : j = 0 := by omega
    exact ⟨0, Nat.le_refl _, hP, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    rintro ⟨j, hj, hP⟩
    by_cases h : ∃ j, j ≤ n ∧ P j
    · obtain ⟨m, hm, h1, h2⟩ := ih h
      exact ⟨m, by omega, h1, h2⟩
    · obtain rfl : j = n + 1 := by
        by_cases e : j ≤ n
        · exact absurd ⟨j, e, hP⟩ h
        · omega
      exact ⟨n + 1, Nat.le_refl _, hP, fun i hi hPi => h ⟨i, by omega, hPi⟩⟩

theorem no_eleven {v k : Nat} {D M : List Tree} (hc : certOK v k D M = true) (blocks : List (List Nat))
    (hlen : blocks.length = 11) (hk : ∀ B ∈ blocks, B.length ≤ k)
    (hcov : ∀ x y z, x < y → y < z → z < v → ∃ B ∈ blocks, x ∈ B ∧ y ∈ B ∧ z ∈ B) : False := by
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨h7, hv3⟩, hD⟩, hM⟩ := hc
  -- any three points, repeated or not, share a block
  have tri : ∀ x y z, x < v → y < v → z < v → x ≠ y → y ≠ z → x ≠ z →
      ∃ B ∈ blocks, x ∈ B ∧ y ∈ B ∧ z ∈ B := by
    intro x y z hx hy hz h1 h2 h3
    rcases Nat.lt_or_gt_of_ne h1 with a | a <;> rcases Nat.lt_or_gt_of_ne h2 with b | b <;>
      rcases Nat.lt_or_gt_of_ne h3 with c | c
    · exact hcov x y z a b hz
    · omega
    · obtain ⟨B, hB, p, q, r⟩ := hcov x z y c b hy; exact ⟨B, hB, p, r, q⟩
    · obtain ⟨B, hB, p, q, r⟩ := hcov z x y c a hy; exact ⟨B, hB, q, r, p⟩
    · obtain ⟨B, hB, p, q, r⟩ := hcov y x z a c hz; exact ⟨B, hB, q, p, r⟩
    · obtain ⟨B, hB, p, q, r⟩ := hcov y z x b c hx; exact ⟨B, hB, r, p, q⟩
    · omega
    · obtain ⟨B, hB, p, q, r⟩ := hcov z y x b a hx; exact ⟨B, hB, r, q, p⟩
  have other : ∀ x y : Nat, ∃ w, w < v ∧ w ≠ x ∧ w ≠ y := by
    intro x y
    by_cases h0 : 0 ≠ x ∧ 0 ≠ y
    · exact ⟨0, by omega, h0⟩
    · by_cases h1 : 1 ≠ x ∧ 1 ≠ y
      · exact ⟨1, by omega, h1⟩
      · exact ⟨2, by omega, by omega, by omega⟩
  have two : ∀ x y, x < v → y < v → ∃ B ∈ blocks, x ∈ B ∧ y ∈ B := by
    intro x y hx hy
    by_cases e : x = y
    · subst e
      obtain ⟨w, hw, a, _⟩ := other x x
      obtain ⟨u, hu, b, c⟩ := other x w
      obtain ⟨B, hB, p, _, _⟩ := tri x w u hx hw hu (Ne.symm a) (Ne.symm c) (Ne.symm b)
      exact ⟨B, hB, p, p⟩
    · obtain ⟨w, hw, a, b⟩ := other x y
      obtain ⟨B, hB, p, q, _⟩ := tri x y w hx hy hw e (Ne.symm b) (Ne.symm a)
      exact ⟨B, hB, p, q⟩
  have three : ∀ x y z, x < v → y < v → z < v → ∃ B ∈ blocks, x ∈ B ∧ y ∈ B ∧ z ∈ B := by
    intro x y z hx hy hz
    by_cases h1 : x = y
    · subst h1; obtain ⟨B, hB, p, q⟩ := two x z hx hz; exact ⟨B, hB, p, p, q⟩
    · by_cases h2 : y = z
      · subst h2; obtain ⟨B, hB, p, q⟩ := two x y hx hy; exact ⟨B, hB, p, q, q⟩
      · by_cases h3 : x = z
        · subst h3; obtain ⟨B, hB, p, q⟩ := two x y hx hy; exact ⟨B, hB, p, q, p⟩
        · exact tri x y z hx hy hz h1 h2 h3
  have nd : (List.range v).Nodup := List.nodup_range
  have load : ∀ B ∈ blocks, ((List.range v).countP fun q => has B q) ≤ k := fun B hB =>
    Nat.le_trans (count_mem_le _ nd B) (hk B hB)
  let deg := fun x => blocks.countP fun B => has B x
  -- every point lies in at least six blocks
  have six : ∀ x, x < v → 6 ≤ deg x := by
    intro x hx
    apply Nat.le_of_not_lt
    intro hlt
    have hx' : x ∈ List.range v := List.mem_range.2 hx
    have hpos : 0 < deg x := by
      obtain ⟨B, hB, p, _⟩ := two x x hx hx
      exact List.countP_pos_iff.2 ⟨B, hB, by simpa [has] using p⟩
    have hbl : (blocks.filter fun B => has B x).length = (deg x - 1) + 1 := by
      rw [← List.countP_eq_length_filter]; show deg x = _; omega
    have g : Good has false 1 0 (blocks.filter fun B => has B x) ((List.range v).erase x) := by
      refine ⟨?_, fun h => Bool.noConfusion h, fun _ _ _ _ _ _ => Nat.zero_le _⟩
      intro p hp q hq
      obtain ⟨B, hB, a, b, c⟩ := three x p q hx (List.mem_range.1 (List.mem_of_mem_erase hp))
        (List.mem_range.1 (List.mem_of_mem_erase hq))
      exact ⟨B, List.mem_filter.2 ⟨hB, by simpa [has] using a⟩, by simpa [has] using b, by simpa [has] using c⟩
    refine check_sound has g (D.getD (deg x - 1) default) _ _ _
      (inv_start has (b := (deg x - 1) + 1) (k := k - 1) (n := v - 1) (lo := 1) hbl ?_ ?_ ?_) (hD (deg x - 1) (by omega))
    · rw [List.length_erase_of_mem hx', List.length_range]
    · intro B hB
      have h0 := List.mem_filter.1 hB
      have h1 := load B h0.1
      have h2 := (List.perm_cons_erase hx').countP_eq fun q => has B q
      rw [List.countP_cons, h0.2] at h2
      simp only [ite_true] at h1 h2
      omega
    · intro q hq
      obtain ⟨B, hB, a, b⟩ := g.pair q hq q hq
      exact List.countP_pos_iff.2 ⟨B, hB, a⟩
  -- more than k points lie in exactly six
  have many : k < (List.range v).countP fun q => decide (deg q = 6) := by
    have h1 := seven_le deg (List.range v) fun q hq => six q (List.mem_range.1 hq)
    have h2 := double_count has blocks (List.range v)
    have h3 := sum_le_mul blocks (fun B => (List.range v).countP fun q => has B q) k load
    rw [List.length_range] at h1
    rw [hlen] at h3
    have h4 : ((List.range v).map deg).sum = ((List.range v).map fun q => blocks.countP fun B => has B q).sum := rfl
    omega
  obtain ⟨x0, hx0, dx0⟩ := List.countP_pos_iff.1 (Nat.lt_of_le_of_lt (Nat.zero_le _) many)
  have dx0 : deg x0 = 6 := by simpa using dx0
  let com := fun x y => blocks.countP fun B => has B x && has B y
  let P := fun j => ∃ x y, x < v ∧ y < v ∧ deg x = 6 ∧ deg y = 6 ∧ com x y = j
  have start5 : ∃ j, j ≤ 5 ∧ P j := by
    apply Classical.byContradiction
    intro hno
    have all6 : ∀ y, y < v → deg y = 6 → deg x0 ≤ com x0 y := by
      intro y hy hd
      apply Nat.le_of_not_lt
      intro hlt
      exact hno ⟨com x0 y, by omega, x0, y, List.mem_range.1 hx0, hy, dx0, hd, rfl⟩
    obtain ⟨B, hB, hBx⟩ := List.countP_pos_iff.1 (show 0 < blocks.countP fun B => has B x0 by show 0 < deg x0; omega)
    have : ((List.range v).countP fun q => decide (deg q = 6)) ≤ (List.range v).countP fun q => has B q :=
      List.countP_mono_left fun y hy hd =>
        both_of_count (fun B => has B x0) (fun B => has B y) blocks
          (all6 y (List.mem_range.1 hy) (by simpa using hd)) B hB hBx
    have := load B hB
    omega
  obtain ⟨m, hm5, ⟨x, y, hx, hy, dx, dy, hxy⟩, hmin⟩ := least P 5 start5
  have hm1 : 1 ≤ m := by
    obtain ⟨B, hB, a, b⟩ := two x y hx hy
    rw [← hxy]
    exact List.countP_pos_iff.2 ⟨B, hB, by simp [has, a, b]⟩
  have hne : y ≠ x := by
    rintro rfl
    have : com y y = deg y := List.countP_congr fun B _ => by simp
    omega
  have g : Good has true 6 m blocks (List.range v) := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp q hq
      obtain ⟨B, hB, a, b⟩ := two p q (List.mem_range.1 hp) (List.mem_range.1 hq)
      exact ⟨B, hB, by simpa [has] using a, by simpa [has] using b⟩
    · intro _ p hp p' hp' q hq
      obtain ⟨B, hB, a, b, c⟩ := three p p' q (List.mem_range.1 hp) (List.mem_range.1 hp') (List.mem_range.1 hq)
      exact ⟨B, hB, by simpa [has] using a, by simpa [has] using b, by simpa [has] using c⟩
    · intro p hp q hq dp dq
      apply Nat.le_of_not_lt
      intro hlt
      exact hmin _ hlt ⟨p, q, List.mem_range.1 hp, List.mem_range.1 hq, dp, dq, rfl⟩
  have f0 := inv_start has (k := k) (lo := 6) hlen (List.length_range (n := v)) load
    fun q hq => six q (List.mem_range.1 hq)
  have f1 := inv_place has g f0 (List.mem_range.2 hx)
  have f2 := inv_place has g f1 ((List.mem_erase_of_ne hne).2 (List.mem_range.2 hy))
  have dx' : (blocks.countP fun B => has B x) = 6 := dx
  have c1 : cv has [(blocks, k)] x = [6] := by simp only [cv, List.map_cons, List.map_nil, dx']
  have c2 : cv has (cut has x [(blocks, k)]) y = [m, 6 - m] := by
    have e : cut has x [(blocks, k)] = [(blocks.filter fun B => has B x, k - 1), (blocks.filter fun B => !has B x, k)] := by
      simp only [cut, dx', hlen, List.append_nil]
      rfl
    have s := countP_split (fun B => has B y) (fun B => has B x) blocks
    have s1 : ((blocks.filter fun B => has B x).countP fun B => has B y) = m := by
      rw [List.countP_filter, ← hxy]
      exact List.countP_congr fun B _ => by simp [Bool.and_comm, and_comm]
    have dy' : (blocks.countP fun B => has B y) = 6 := dy
    rw [e]
    simp only [cv, List.map_cons, List.map_nil, s1]
    congr 2
    omega
  rw [c1] at f2
  rw [c2] at f2
  have hcheck := hM (m - 1) (by omega)
  have e1 : m - 1 + 1 = m := by omega
  have e2 : 5 - (m - 1) = 6 - m := by omega
  rw [e1, e2] at hcheck
  exact check_sound has g _ _ _ _ f2 hcheck

/-- With a certificate, every covering has at least 12 blocks. -/
theorem twelve_le {v k : Nat} {D M : List Tree} (hc : certOK v k D M = true)
    (blocks : List (List Nat)) (h : IsCovering v k blocks) : 12 ≤ blocks.length := by
  apply Nat.le_of_not_lt
  intro hlt
  -- add empty blocks to make exactly eleven
  refine no_eleven hc (blocks ++ List.replicate (11 - blocks.length) []) ?_ ?_ ?_
  · simp; omega
  · intro B hB
    rcases List.mem_append.1 hB with hB | hB
    · exact Nat.le_of_eq (h.1 B hB).1
    · rw [(List.mem_replicate.1 hB).2]; exact Nat.zero_le _
  · intro x y z h1 h2 h3
    obtain ⟨B, hB, a⟩ := h.2 x y z h1 h2 h3
    exact ⟨B, List.mem_append.2 (Or.inl hB), a⟩

/-! ## Reading certificates

Nothing here needs to be trusted: whatever tree comes out, `certOK` decides if it is valid. -/

def nums (s : String) : List Nat := (s.splitOn " ").filterMap (·.toNat?)

def readTree (s : String) : Tree :=
  let step := fun (line : String) (stack : List Tree) =>
    match line.toList.head?, nums line, stack with
    | some 'L', W :: Y, st => .leaf W Y :: st
    | some 'N', c, a :: b :: st => .node c a b :: st
    | some 'F', c, b :: st => .full c b :: st
    | _, _, st => st
  ((s.splitOn "\n").foldr step []).headD default

/-! ## Checking an explicit covering -/

def coveringOK (v k : Nat) (blocks : List (List Nat)) : Bool :=
  blocks.all (fun B => decide (B.length = k) && decide B.Nodup && B.all (· < v))
  && (List.range v).all fun z => (List.range z).all fun y => (List.range y).all fun x =>
    blocks.any fun B => B.contains x && B.contains y && B.contains z

theorem coveringOK_sound {v k : Nat} {blocks : List (List Nat)} (h : coveringOK v k blocks = true) :
    IsCovering v k blocks := by
  simp only [coveringOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range,
    List.any_eq_true, List.contains_iff_mem] at h
  refine ⟨fun B hB => ⟨(h.1 B hB).1.1, (h.1 B hB).1.2, (h.1 B hB).2⟩, fun x y z h1 h2 h3 => ?_⟩
  obtain ⟨B, hB, ⟨a, b⟩, c⟩ := h.2 z h3 y h2 x h1
  exact ⟨B, hB, a, b, c⟩
