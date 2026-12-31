/-!
# A checked search engine for coverings

`β` is the type of blocks, points are natural numbers, and `mem B p` says that block `B`
contains point `p`. Blocks are kept in segments. Every point placed so far contains all or
none of each segment, so the only thing that matters about another point is how many blocks
of each segment contain it: its count vector.

`check` follows a proof tree. `check_sound` proves that a tree it accepts rules out every
possible family of points.
-/

/-- A proof tree. `node c a b`: some remaining point has count vector `c` (then `a`), or none
does (then `b`). `full c b`: none can, since it would need a block with no room left.
`leaf W Y`: the weights `Y` show that the remaining points do not fit. -/
inductive Tree where
  | leaf (W : Nat) (Y : List Nat)
  | node (c : List Nat) (a b : Tree)
  | full (c : List Nat) (b : Tree)
  deriving Inhabited

/-- What the checker remembers: segments as (size, room left in each block), the pattern of
each placed point, the count vectors still possible, and the number of points left. -/
structure St where
  segs : List (Nat × Nat)
  placed : List (List Bool)
  cols : List (List Nat)
  n : Nat

def split : List Nat → List (Nat × Nat) → List (Nat × Nat)
  | c :: cs, (s, k) :: ss =>
    (if c = 0 then [(s, k)] else if c = s then [(s, k - 1)] else [(c, k - 1), (s - c, k)])
      ++ split cs ss
  | _, _ => []

def newPat : List Nat → List (Nat × Nat) → List Bool
  | c :: cs, (s, _) :: ss =>
    (if c = 0 then [false] else if c = s then [true] else [true, false]) ++ newPat cs ss
  | _, _ => []

def refPat : List Nat → List (Nat × Nat) → List Bool → List Bool
  | c :: cs, (s, _) :: ss, b :: bs =>
    (if c = 0 then [b] else if c = s then [b] else [b, b]) ++ refPat cs ss bs
  | _, _, _ => []

def refCol : List Nat → List (Nat × Nat) → List Nat → List (List Nat)
  | c :: cs, (s, _) :: ss, d :: ds =>
    let rest := refCol cs ss ds
    if c = 0 then rest.map (d :: ·) else if c = s then rest.map (d :: ·)
    else (List.range (d + 1)).flatMap fun a =>
      if a ≤ c ∧ d - a ≤ s - c then rest.map (fun r => a :: (d - a) :: r) else []
  | _, _, _ => [[]]

def hits : List Bool → List Nat → Bool
  | b :: bs, d :: ds => (b && d != 0) || hits bs ds
  | _, _ => false

def overlap : List Bool → List Nat → Nat
  | b :: bs, d :: ds => (if b then d else 0) + overlap bs ds
  | _, _ => 0

def both : List Bool → List Bool → List Bool
  | a :: as, b :: bs => (a && b) :: both as bs
  | _, _ => []

def dot : List Nat → List Nat → Nat
  | y :: ys, d :: ds => y * d + dot ys ds
  | _, _ => 0

def room : List Nat → List (Nat × Nat) → Nat
  | y :: ys, (s, k) :: ss => y * (s * k) + room ys ss
  | _, _ => 0

def isFull : List Nat → List (Nat × Nat) → Bool
  | c :: cs, (_, k) :: ss => (c != 0 && k == 0) || isFull cs ss
  | _, _ => false

/-- Place a point with count vector `c`. `t3`: any three points share a block (otherwise any
two). Two points of degree `r` must share at least `m` blocks. -/
def place (t3 : Bool) (r m : Nat) (st : St) (c : List Nat) : St :=
  let b := newPat c st.segs
  let old := st.placed.map (refPat c st.segs)
  { segs := split c st.segs
    placed := b :: old
    cols := (st.cols.flatMap (refCol c st.segs)).filter fun d =>
      hits b d && (!t3 || old.all fun b' => hits (both b' b) d)
        && (d.sum != r || c.sum != r || decide (m ≤ overlap b d))
    n := st.n - 1 }

def absent (st : St) (c : List Nat) : St := { st with cols := st.cols.filter (· != c) }

def check (t3 : Bool) (r m : Nat) : Tree → St → Bool
  | .leaf W Y, st => st.cols.all (fun d => decide (W ≤ dot Y d)) && decide (room Y st.segs < W * st.n)
  | .node c a b, st => check t3 r m a (place t3 r m st c) && check t3 r m b (absent st c)
  | .full c b, st => isFull c st.segs && check t3 r m b (absent st c)

/-! ## Meaning -/

section
variable {β : Type} (mem : β → Nat → Bool)

abbrev Segs (β : Type) := List (List β × Nat)

def cv (segs : Segs β) (q : Nat) : List Nat := segs.map fun x => x.1.countP fun B => mem B q
def sizes (segs : Segs β) : List (Nat × Nat) := segs.map fun x => (x.1.length, x.2)

/-- Cut each segment into the blocks that contain `p` and those that do not. -/
def cut (p : Nat) : Segs β → Segs β
  | (S, k) :: rest =>
    (if S.countP (fun B => mem B p) = 0 then [(S, k)]
     else if S.countP (fun B => mem B p) = S.length then [(S, k - 1)]
     else [(S.filter fun B => mem B p, k - 1), (S.filter fun B => !mem B p, k)]) ++ cut p rest
  | [] => []

/-- `b` is the pattern of point `p`: on each segment `p` is in every block or in none. -/
def IsPat (p : Nat) : List Bool → Segs β → Prop
  | b :: bs, x :: xs => (∀ B ∈ x.1, mem B p = b) ∧ IsPat p bs xs
  | [], [] => True
  | _, _ => False

def blocksOf (segs : Segs β) : List β := segs.flatMap (·.1)

theorem countP_split (f p : β → Bool) (S : List β) :
    (S.filter p).countP f + (S.filter fun B => !p B).countP f = S.countP f := by
  induction S with
  | nil => rfl
  | cons a S ih => by_cases h : p a <;> by_cases g : f a <;> simp [h, g] <;> omega

theorem all_of_count {S : List β} {p : β → Bool} (h : S.countP p = S.length) : ∀ B ∈ S, p B = true :=
  List.countP_eq_length.1 h

theorem none_of_count {S : List β} {p : β → Bool} (h : S.countP p = 0) : ∀ B ∈ S, p B = false := by
  intro B hB
  have := List.countP_eq_zero.1 h B hB
  simpa using this

theorem len_not (p : β → Bool) (S : List β) :
    (S.filter fun B => !p B).length = S.length - S.countP p := by
  have h := countP_split (fun _ => true) p S
  simp only [List.countP_true] at h
  rw [List.countP_eq_length_filter]
  omega

theorem sizes_cut (p : Nat) (segs : Segs β) :
    sizes (cut mem p segs) = split (cv mem segs p) (sizes segs) := by
  induction segs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨S, k⟩ := x
    simp only [cut, cv, sizes, List.map_cons, List.map_append, split] at ih ⊢
    rw [ih]
    congr 1
    split
    · rfl
    · split
      · rfl
      · have hl := len_not (fun B => mem B p) S
        simp only [List.map_cons, List.map_nil]
        rw [hl, ← List.countP_eq_length_filter]

theorem perm_cut (p : Nat) (segs : Segs β) : (blocksOf (cut mem p segs)).Perm (blocksOf segs) := by
  induction segs with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    obtain ⟨S, k⟩ := x
    simp only [blocksOf, cut, List.flatMap_append, List.flatMap_cons] at ih ⊢
    refine List.Perm.append ?_ ih
    split
    · simp
    · split
      · simp
      · simpa using List.filter_append_perm (fun B => mem B p) S

theorem isPat_new (p : Nat) (segs : Segs β) :
    IsPat mem p (newPat (cv mem segs p) (sizes segs)) (cut mem p segs) := by
  induction segs with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨S, k⟩ := x
    simp only [cv, sizes, List.map_cons, newPat, cut] at ih ⊢
    split
    · rename_i h; exact ⟨none_of_count h, ih⟩
    · split
      · rename_i h; exact ⟨all_of_count h, ih⟩
      · refine ⟨?_, ?_, ih⟩
        · intro B hB; exact (List.mem_filter.1 hB).2
        · intro B hB; simpa using (List.mem_filter.1 hB).2

theorem isPat_ref (p q : Nat) : ∀ (segs : Segs β) (b : List Bool), IsPat mem q b segs →
    IsPat mem q (refPat (cv mem segs p) (sizes segs) b) (cut mem p segs)
  | [], [], _ => trivial
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | (S, k) :: xs, b :: bs, h => by
    have ih := isPat_ref p q xs bs h.2
    simp only [cv, sizes, List.map_cons, refPat, cut] at ih ⊢
    split
    · exact ⟨h.1, ih⟩
    · split
      · exact ⟨h.1, ih⟩
      · exact ⟨fun B hB => h.1 B (List.mem_filter.1 hB).1,
          fun B hB => h.1 B (List.mem_filter.1 hB).1, ih⟩

theorem cv_cut (p q : Nat) (segs : Segs β) :
    cv mem (cut mem p segs) q ∈ refCol (cv mem segs p) (sizes segs) (cv mem segs q) := by
  induction segs with
  | nil => simp [cv, cut, sizes, refCol]
  | cons x xs ih =>
    obtain ⟨S, k⟩ := x
    simp only [cv, sizes, List.map_cons, refCol, cut, List.map_append] at ih ⊢
    split
    · exact List.mem_map.2 ⟨_, ih, rfl⟩
    · split
      · exact List.mem_map.2 ⟨_, ih, rfl⟩
      · have e := countP_split (fun B => mem B q) (fun B => mem B p) S
        refine List.mem_flatMap.2 ⟨(S.filter fun B => mem B p).countP fun B => mem B q, ?_, ?_⟩
        · exact List.mem_range.2 (by omega)
        · have h1 : (S.filter fun B => mem B p).countP (fun B => mem B q) ≤ S.countP fun B => mem B p := by
            rw [List.countP_eq_length_filter (l := S)]; exact List.countP_le_length
          have h2 : (S.filter fun B => !mem B p).countP (fun B => mem B q)
              ≤ S.length - S.countP fun B => mem B p := by
            rw [← len_not]; exact List.countP_le_length
          rw [ite_eq_left ⟨h1, by omega⟩]
          refine List.mem_map.2 ⟨_, ih, ?_⟩
          simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
          congr 2
          omega

/-- If `p1`, `p2` have patterns `b1`, `b2` and share a block with `q`, the patterns show it. -/
theorem hits_both {p1 p2 q : Nat} : ∀ (segs : Segs β) (b1 b2 : List Bool),
    IsPat mem p1 b1 segs → IsPat mem p2 b2 segs →
    (∃ B ∈ blocksOf segs, mem B p1 = true ∧ mem B p2 = true ∧ mem B q = true) →
    hits (both b1 b2) (cv mem segs q) = true
  | [], [], [], _, _, h => by obtain ⟨B, hB, _⟩ := h; simp [blocksOf] at hB
  | [], _ :: _, _, h, _, _ => h.elim
  | [], [], _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, h, _, _ => h.elim
  | _ :: _, _ :: _, [], _, h, _ => h.elim
  | (S, k) :: xs, b1 :: bs1, b2 :: bs2, h1, h2, h => by
    obtain ⟨B, hB, m1, m2, mq⟩ := h
    simp only [both, cv, List.map_cons, hits, Bool.or_eq_true, Bool.and_eq_true]
    simp only [blocksOf, List.flatMap_cons, List.mem_append] at hB
    rcases hB with hB | hB
    · left
      refine ⟨⟨by rw [← h1.1 B hB]; exact m1, by rw [← h2.1 B hB]; exact m2⟩, ?_⟩
      have : 0 < S.countP fun B => mem B q := List.countP_pos_iff.2 ⟨B, hB, mq⟩
      simp only [bne_iff_ne, ne_eq]
      omega
    · right
      exact hits_both xs bs1 bs2 h1.2 h2.2 ⟨B, hB, m1, m2, mq⟩

theorem both_self : ∀ b : List Bool, both b b = b
  | [] => rfl
  | a :: as => by simp [both, both_self as]

theorem overlap_eq {p q : Nat} : ∀ (segs : Segs β) (b : List Bool), IsPat mem p b segs →
    overlap b (cv mem segs q) = (blocksOf segs).countP fun B => mem B p && mem B q
  | [], [], _ => rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | (S, k) :: xs, b :: bs, h => by
    have ih := overlap_eq (q := q) xs bs h.2
    simp only [cv, List.map_cons, overlap, blocksOf, List.flatMap_cons, List.countP_append] at ih ⊢
    rw [ih]
    congr 1
    cases b with
    | true => simp; exact List.countP_congr fun B hB => by simp [h.1 B hB]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact (List.countP_eq_zero.2 fun B hB => by simp [h.1 B hB]).symm

theorem sum_cv (segs : Segs β) (q : Nat) :
    (cv mem segs q).sum = (blocksOf segs).countP fun B => mem B q := by
  induction segs with
  | nil => rfl
  | cons x xs ih =>
    simp only [cv, blocksOf, List.map_cons, List.sum_cons, List.flatMap_cons, List.countP_append] at ih ⊢
    rw [ih]

/-! ## Counting -/

theorem sum_map_add (f g : Nat → Nat) (R : List Nat) :
    (R.map fun q => f q + g q).sum = (R.map f).sum + (R.map g).sum := by
  induction R with
  | nil => rfl
  | cons a R ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_mul (y : Nat) (f : Nat → Nat) (R : List Nat) :
    (R.map fun q => y * f q).sum = y * (R.map f).sum := by
  induction R with
  | nil => rfl
  | cons a R ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

/-- Counting incidences by points or by blocks gives the same total. -/
theorem double_count (S : List β) (R : List Nat) :
    (R.map fun q => S.countP fun B => mem B q).sum = (S.map fun B => R.countP fun q => mem B q).sum := by
  induction S with
  | nil => induction R with
    | nil => rfl
    | cons a R ih => simpa using ih
  | cons B S ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons]
    rw [sum_map_add, ih, Nat.add_comm]
    congr 1
    clear ih
    induction R with
    | nil => rfl
    | cons a R ih => simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]; omega

theorem sum_le_mul (S : List β) (f : β → Nat) (k : Nat) (h : ∀ B ∈ S, f B ≤ k) :
    (S.map f).sum ≤ S.length * k := by
  induction S with
  | nil => simp
  | cons B S ih =>
    have h1 := h B (by simp)
    have h2 := ih fun B hB => h B (by simp [hB])
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem mul_le_sum (R : List Nat) (f : Nat → Nat) (W : Nat) (h : ∀ q ∈ R, W ≤ f q) :
    W * R.length ≤ (R.map f).sum := by
  induction R with
  | nil => simp
  | cons a R ih =>
    have h1 := h a (by simp)
    have h2 := ih fun q hq => h q (by simp [hq])
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

theorem sum_zero (R : List Nat) : (R.map fun _ => 0).sum = 0 := by
  induction R with
  | nil => rfl
  | cons a R ih => simp only [List.map_cons, List.sum_cons, ih]

theorem dot_le_room (R : List Nat) : ∀ (segs : Segs β) (Y : List Nat),
    (∀ x ∈ segs, ∀ B ∈ x.1, (R.countP fun q => mem B q) ≤ x.2) →
    (R.map fun q => dot Y (cv mem segs q)).sum ≤ room Y (sizes segs)
  | [], Y, _ => by
    have : (fun q => dot Y (cv mem ([] : Segs β) q)) = fun _ => 0 := by
      funext q; cases Y <;> rfl
    rw [this, sum_zero]; exact Nat.zero_le _
  | _ :: _, [], _ => by
    simp only [dot, room]
    rw [sum_zero]; exact Nat.le_refl _
  | (S, k) :: xs, y :: ys, h => by
    have ih := dot_le_room R xs ys fun x hx => h x (by simp [hx])
    simp only [cv, List.map_cons, dot, sizes, room] at ih ⊢
    rw [sum_map_add, sum_map_mul, double_count]
    have h1 := sum_le_mul S (fun B => R.countP fun q => mem B q) k fun B hB => h (S, k) (by simp) B hB
    have h2 := Nat.mul_le_mul_left y h1
    omega

/-! ## Soundness -/

structure Fits (blocks : List β) (pts R : List Nat) (segs : Segs β) (st : St) : Prop where
  perm : (blocksOf segs).Perm blocks
  size : st.segs = sizes segs
  load : ∀ x ∈ segs, ∀ B ∈ x.1, (R.countP fun q => mem B q) ≤ x.2
  len : R.length = st.n
  cols : ∀ q ∈ R, cv mem segs q ∈ st.cols
  placed : ∀ b ∈ st.placed, ∃ p ∈ pts, IsPat mem p b segs
  sub : ∀ q ∈ R, q ∈ pts

structure Good (t3 : Bool) (r m : Nat) (blocks : List β) (pts : List Nat) : Prop where
  pair : ∀ p ∈ pts, ∀ q ∈ pts, ∃ B ∈ blocks, mem B p = true ∧ mem B q = true
  triple : t3 = true → ∀ p ∈ pts, ∀ p' ∈ pts, ∀ q ∈ pts,
    ∃ B ∈ blocks, mem B p = true ∧ mem B p' = true ∧ mem B q = true
  rule : ∀ p ∈ pts, ∀ q ∈ pts, (blocks.countP fun B => mem B p) = r →
    (blocks.countP fun B => mem B q) = r → m ≤ blocks.countP fun B => mem B p && mem B q

theorem load_cut (p : Nat) (R : List Nat) (hp : p ∈ R) : ∀ segs : Segs β,
    (∀ x ∈ segs, ∀ B ∈ x.1, (R.countP fun q => mem B q) ≤ x.2) →
    ∀ x ∈ cut mem p segs, ∀ B ∈ x.1, ((R.erase p).countP fun q => mem B q) ≤ x.2
  | [], _, x, hx => by simp [cut] at hx
  | (S, k) :: xs, h, x, hx => by
    have ih := load_cut p R hp xs fun x hx => h x (by simp [hx])
    have hS := h (S, k) (by simp)
    have keep : ∀ B ∈ S, ((R.erase p).countP fun q => mem B q) ≤ k := fun B hB =>
      Nat.le_trans (List.Sublist.countP_le List.erase_sublist) (hS B hB)
    have less : ∀ B ∈ S, mem B p = true → ((R.erase p).countP fun q => mem B q) ≤ k - 1 := by
      intro B hB hm
      have h1 := hS B hB
      have h2 := (List.perm_cons_erase hp).countP_eq fun q => mem B q
      rw [List.countP_cons, hm] at h2
      simp only [ite_true] at h1 h2
      omega
    simp only [cut, List.mem_append] at hx
    rcases hx with hx | hx
    · split at hx
      · simp only [List.mem_singleton] at hx; subst hx; exact keep
      · split at hx
        · rename_i hall
          simp only [List.mem_singleton] at hx; subst hx
          exact fun B hB => less B hB (all_of_count hall B hB)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with hx | hx <;> subst hx
          · intro B hB
            have := List.mem_filter.1 hB
            exact less B this.1 this.2
          · intro B hB
            exact keep B (List.mem_filter.1 hB).1
    · exact ih x hx

theorem inv_place {t3 : Bool} {r m : Nat} {blocks : List β} {pts R : List Nat} {segs : Segs β} {st : St}
    (g : Good mem t3 r m blocks pts) (h : Fits mem blocks pts R segs st) {p : Nat} (hp : p ∈ R) :
    Fits mem blocks pts (R.erase p) (cut mem p segs) (place t3 r m st (cv mem segs p)) := by
  have hperm := (perm_cut mem p segs).trans h.perm
  have pold : ∀ b ∈ st.placed.map (refPat (cv mem segs p) st.segs),
      ∃ p' ∈ pts, IsPat mem p' b (cut mem p segs) := by
    intro b hb
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
    obtain ⟨p', hp', hpat⟩ := h.placed b0 hb0
    exact ⟨p', hp', by rw [h.size]; exact isPat_ref mem p p' segs b0 hpat⟩
  have pnew : IsPat mem p (newPat (cv mem segs p) st.segs) (cut mem p segs) := by
    rw [h.size]; exact isPat_new mem p segs
  refine ⟨hperm, ?_, load_cut mem p R hp segs h.load, ?_, ?_, ?_, fun q hq => h.sub q (List.mem_of_mem_erase hq)⟩
  · simp only [place]; rw [h.size, sizes_cut]
  · simp only [place]; rw [List.length_erase_of_mem hp, h.len]
  · intro q hq
    have hqR := List.mem_of_mem_erase hq
    have hqp := h.sub q hqR
    have hpp := h.sub p hp
    simp only [place]
    refine List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨_, h.cols q hqR, ?_⟩, ?_⟩
    · rw [h.size]; exact cv_cut mem p q segs
    · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, bne_iff_ne, ne_eq,
        decide_eq_true_eq]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · obtain ⟨B, hB, h1, h2⟩ := g.pair p hpp q hqp
        have := hits_both mem (q := q) _ _ _ pnew pnew ⟨B, hperm.mem_iff.2 hB, h1, h1, h2⟩
        rwa [both_self] at this
      · cases t3 with
        | false => left; rfl
        | true =>
          right
          intro b hb
          obtain ⟨p', hp', hpat⟩ := pold b hb
          obtain ⟨B, hB, h1, h2, h3⟩ := g.triple rfl p' hp' p hpp q hqp
          exact hits_both mem _ _ _ hpat pnew ⟨B, hperm.mem_iff.2 hB, h1, h2, h3⟩
      · by_cases e1 : (cv mem (cut mem p segs) q).sum = r
        · by_cases e2 : (cv mem segs p).sum = r
          · right
            rw [overlap_eq mem _ _ pnew, hperm.countP_eq]
            refine g.rule p hpp q hqp ?_ ?_
            · rw [← e2, sum_cv, h.perm.countP_eq]
            · rw [← e1, sum_cv, hperm.countP_eq]
          · left; right; exact e2
        · left; left; exact e1
  · intro b hb
    simp only [place, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact ⟨p, h.sub p hp, pnew⟩
    · exact pold b hb

theorem not_full (p : Nat) (R : List Nat) (hp : p ∈ R) : ∀ segs : Segs β,
    (∀ x ∈ segs, ∀ B ∈ x.1, (R.countP fun q => mem B q) ≤ x.2) →
    isFull (cv mem segs p) (sizes segs) = false
  | [], _ => rfl
  | (S, k) :: xs, h => by
    have ih := not_full p R hp xs fun x hx => h x (by simp [hx])
    simp only [cv, sizes, List.map_cons, isFull] at ih ⊢
    rw [ih, Bool.or_false]
    by_cases h0 : S.countP (fun B => mem B p) = 0
    · simp [h0]
    · obtain ⟨B, hB, hm⟩ := List.countP_pos_iff.1 (Nat.pos_of_ne_zero h0)
      have h1 := h (S, k) (by simp) B hB
      have h2 : 0 < R.countP fun q => mem B q := List.countP_pos_iff.2 ⟨p, hp, hm⟩
      have h3 : k ≠ 0 := by simp only at h1; omega
      simp [h3]

theorem check_sound {t3 : Bool} {r m : Nat} {blocks : List β} {pts : List Nat}
    (g : Good mem t3 r m blocks pts) : ∀ (T : Tree) (st : St) (segs : Segs β) (R : List Nat),
    Fits mem blocks pts R segs st → check t3 r m T st = true → False
  | .leaf W Y, st, segs, R, h, hc => by
    simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
    have h1 := mul_le_sum R (fun q => dot Y (cv mem segs q)) W fun q hq => hc.1 _ (h.cols q hq)
    have h2 := dot_le_room mem R segs Y h.load
    have h3 := hc.2
    rw [h.size, ← h.len] at h3
    omega
  | .node c a b, st, segs, R, h, hc => by
    simp only [check, Bool.and_eq_true] at hc
    by_cases e : ∃ p ∈ R, cv mem segs p = c
    · obtain ⟨p, hp, rfl⟩ := e
      exact check_sound g a _ _ _ (inv_place mem g h hp) hc.1
    · refine check_sound g b (absent st c) segs R ⟨h.perm, h.size, h.load, h.len, ?_, h.placed, h.sub⟩ hc.2
      intro q hq
      exact List.mem_filter.2 ⟨h.cols q hq, by simpa using fun e' => e ⟨q, hq, e'⟩⟩
  | .full c b, st, segs, R, h, hc => by
    simp only [check, Bool.and_eq_true] at hc
    refine check_sound g b (absent st c) segs R ⟨h.perm, h.size, h.load, h.len, ?_, h.placed, h.sub⟩ hc.2
    intro q hq
    refine List.mem_filter.2 ⟨h.cols q hq, ?_⟩
    simp only [bne_iff_ne, ne_eq]
    rintro rfl
    have := not_full mem q R hq segs h.load
    rw [← h.size, hc.1] at this
    exact Bool.noConfusion this

/-- The start: one segment with all the blocks, nothing placed. -/
def start (b k n lo : Nat) : St :=
  { segs := [(b, k)], placed := [], cols := ((List.range (b + 1)).filter (lo ≤ ·)).map ([·]), n := n }

theorem inv_start {blocks : List β} {pts : List Nat} {b k n lo : Nat} (hb : blocks.length = b)
    (hn : pts.length = n) (hload : ∀ B ∈ blocks, (pts.countP fun q => mem B q) ≤ k)
    (hlo : ∀ q ∈ pts, lo ≤ blocks.countP fun B => mem B q) :
    Fits mem blocks pts pts [(blocks, k)] (start b k n lo) := by
  refine ⟨by simp [blocksOf], by simp [start, sizes, hb], ?_, hn, ?_, by simp [start], fun _ h => h⟩
  · intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hload
  · intro q hq
    simp only [start, cv, List.map_cons, List.map_nil]
    refine List.mem_map.2 ⟨_, List.mem_filter.2 ⟨List.mem_range.2 ?_, by simpa using hlo q hq⟩, rfl⟩
    have := List.countP_le_length (p := fun B => mem B q) (l := blocks)
    omega
end
