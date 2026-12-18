import Target

def tfEval (smaller larger : ℕ) (friendly : Bool) (depth : ℕ) : ℕ → ℕ × ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ × ℕ) (fun _ => (0, 0))
      (fun _ previous remaining =>
        [smaller, larger].foldl (fun (best : ℕ × ℕ) removed =>
          if 0 < removed ∧ removed ≤ remaining then
            let continuation := previous (remaining - removed)
            let candidate := (removed + continuation.2, continuation.1)
            if best.1 < candidate.1 ∨
                (best.1 = candidate.1 ∧
                  ((friendly = true ∧ best.2 < candidate.2) ∨
                    (friendly = false ∧ candidate.2 < best.2))) then
              candidate
            else
              best
          else
            best) (0, 0))
      depth

def tfV (a b : ℕ) (f : Bool) (n : ℕ) := tfEval a b f n n
def tfPick (f : Bool) (p q : ℕ × ℕ) :=
  if p.1 < q.1 ∨ (p.1 = q.1 ∧ ((f = true ∧ p.2 < q.2) ∨
    (f = false ∧ q.2 < p.2))) then q else p

def tfMove (d : ℕ) (p : ℕ × ℕ) := (d+p.2,p.1)

variable {a b : ℕ}
lemma tfStep (ha : 0 < a) (hab : a < b) (f : Bool) (d n : ℕ) :
    tfEval a b f (d+1) n =
      if n < a then (0,0) else if n < b then tfMove a (tfEval a b f d (n-a)) else
      tfPick f (tfMove a (tfEval a b f d (n-a))) (tfMove b (tfEval a b f d (n-b))) := by
  have hb : 0 < b := by omega
  have hp : 0 < a + (tfEval a b f d (n-a)).2 := by omega
  by_cases h : n < a
  · simp [tfEval,List.foldl,ha,hb,h,Nat.not_le.mpr h,Nat.not_le.mpr (show n < b by omega)]
  unfold tfEval at hp
  by_cases j : n < b
  · simp [tfEval,List.foldl,ha,hb,h,j,Nat.le_of_not_lt h,Nat.not_le.mpr j,hp,tfMove]
  simp [tfEval,List.foldl,ha,hb,h,j,Nat.le_of_not_lt h,Nat.le_of_not_lt j,hp,tfMove,tfPick]

lemma tfDepth (ha : 0 < a) (hab : a < b) (f : Bool) (n d : ℕ) (hd : n ≤ d) :
    tfEval a b f d n = tfV a b f n := by
  induction n using Nat.strong_induction_on generalizing d with
  | h n ih =>
    unfold tfV
    cases n with
    | zero =>
      cases d with
      | zero => rfl
      | succ d => rw [tfStep ha hab,ite_eq_left ha]; rfl
    | succ n =>
      cases d with
      | zero => omega
      | succ d =>
        rw [tfStep ha hab,tfStep ha hab f n (n+1)]
        rw [ih (n+1-a) (by omega) d (by omega),ih (n+1-b) (by omega) d (by omega),
          ih (n+1-a) (by omega) n (by omega),ih (n+1-b) (by omega) n (by omega)]

lemma tfRec (ha : 0 < a) (hab : a < b) (f : Bool) (n : ℕ) :
    tfV a b f n =
      if n < a then (0,0) else if n < b then tfMove a (tfV a b f (n-a)) else
      tfPick f (tfMove a (tfV a b f (n-a))) (tfMove b (tfV a b f (n-b))) := by
  rw [← tfDepth ha hab f n (n+1) (by omega), tfStep ha hab,
    tfDepth ha hab f (n-a) n (by omega),tfDepth ha hab f (n-b) n (by omega)]

def tfStair (a d : ℕ) : ℕ → ℕ → ℕ
  | 0,x => if a ≤ x then a else 0
  | q+1,x => if a ≤ x then a else tfStair a d q (x+d) - d

lemma tfBounds (a d q x : ℕ) :
    tfStair a d q x ≤ x ∧ tfStair a d q x ≤ a ∧ (a ≤ x → tfStair a d q x = a) := by
  induction q generalizing x with
  | zero => rw [tfStair]; split <;> omega
  | succ q ih =>
    have := ih (x+d)
    rw [tfStair]
    split <;> omega

lemma tfCut (a d q x : ℕ) (hq : q*d < a) :
    (x+q*d < a → tfStair a d q x = 0) ∧
    (a ≤ x+q*d → a-q*d ≤ tfStair a d q x) := by
  induction q generalizing x with
  | zero => rw [tfStair]; simp only [zero_mul]; split <;> omega
  | succ q ih =>
    rw [Nat.succ_mul] at hq ⊢
    have := ih (x+d) (by omega)
    rw [tfStair]
    split <;> omega

def tfLo (a b q : ℕ) (f : Bool) :=
  ∀ x < b, tfV a b f (2*(q*b)+x) = (q*b+tfStair a (b-a) q x,q*b)

def tfHi (a b q : ℕ) (f : Bool) :=
  ∀ x < b, tfV a b f (2*(q*b)+b+x) = (q*b+b,q*b+tfStair a (b-a) q x)

lemma tfLoZero (ha : 0 < a) (hab : a < b) (hd : b < 2*a) (f : Bool) :
    tfLo a b 0 f := by
  intro x hx
  simp only [zero_mul, mul_zero,zero_add,tfStair]
  rw [tfRec ha hab,ite_eq_left hx]
  by_cases h : x < a
  · simp [h,Nat.not_le.mpr h]
  rw [ite_eq_right h,ite_eq_left (by omega),tfRec ha hab,ite_eq_left (by omega)]
  rfl


lemma tfNext (a d q x : ℕ) : tfStair a d (q+1) x =
    if a ≤ x then a else tfStair a d q (x+d) - d := by rw [tfStair]

lemma tfRise (a d q x : ℕ) : tfStair a d q x ≤ tfStair a d (q+1) x := by
  induction q generalizing x with
  | zero =>
    rw [tfStair,tfStair]
    split <;> omega
  | succ q ih =>
    have h := ih (x+d)
    rw [tfNext a d q x,tfNext a d (q+1) x]
    split <;> omega

lemma tfCompare (a b c u v : ℕ) (f : Bool) (ha : a < b) (he : u ≤ v-(b-a)) :
    tfPick f (a+(c+v),c+b) (b+(c+u),c+b) = (c+b+(v-(b-a)),c+b) := by
  unfold tfPick
  simp only [lt_self_iff_false,and_false,or_self,or_false]
  split
  · apply Prod.ext
    · dsimp; omega
    · rfl
  · apply Prod.ext
    · dsimp; omega
    · rfl

lemma tfLowPart (ha : 0 < a) (hab : a < b) {q : ℕ} {f : Bool}
    (hi : tfHi a b q f) (x : ℕ) (hx : x < a) :
    tfV a b f (2*((q+1)*b)+x) =
      ((q+1)*b+tfStair a (b-a) (q+1) x,(q+1)*b) := by
  have he := tfRise a (b-a) q x
  rw [Nat.succ_mul q b,tfRec ha hab,ite_eq_right (by omega),ite_eq_right (by omega),
    show 2*(q*b+b)+x-b = 2*(q*b)+b+x by omega,hi x (by omega),
    show 2*(q*b+b)+x-a = 2*(q*b)+b+(x+(b-a)) by omega,hi _ (by omega)]
  rw [tfNext a (b-a) q x,ite_eq_right (by omega)] at he ⊢
  exact tfCompare a b (q*b) _ _ f hab he

lemma tfLowTie (ha : 0 < a) (hab : a < b) (hd : b < 2*a) {q : ℕ} {f : Bool}
    (hi : tfHi a b q f) (x : ℕ) (hx : x < b) (hx' : a ≤ x) :
    tfV a b f (2*((q+1)*b)+x) =
      ((q+1)*b+a,(q+1)*b + if f then tfStair a (b-a) (q+1) (x-a) else 0) := by
  have hb : b ≤ (q+1)*b := by rw [Nat.succ_mul q b]; omega
  rw [tfRec ha hab,ite_eq_right (by omega),ite_eq_right (by omega),
    show 2*((q+1)*b)+x-b = 2*(q*b)+b+x by rw [Nat.succ_mul q b]; omega,hi x hx,
    show 2*((q+1)*b)+x-a = 2*((q+1)*b)+(x-a) by omega,
    tfLowPart ha hab hi _ (by omega),(tfBounds a (b-a) q x).2.2 hx']
  unfold tfPick tfMove
  rw [Nat.succ_mul q b]
  dsimp only
  have e : a + (q*b+b) = b+(q*b+a) := by omega
  rw [e]
  cases f
  · by_cases hz : tfStair a (b-a) (q+1) (x-a) = 0
    · simp [hz, Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    have hh : q*b+b < q*b+b+tfStair a (b-a) (q+1) (x-a) := by omega
    rw [ite_eq_left (Or.inr ⟨rfl,Or.inr ⟨rfl,hh⟩⟩)]
    simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  · simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

lemma tfUpper (ha : 0 < a) (hab : a < b) {q : ℕ} {f : Bool}
    (lo : tfLo a b q f) : tfHi a b q f := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    rw [tfRec ha hab,ite_eq_right (by omega),ite_eq_right (by omega),
      show 2*(q*b)+b+x-b = 2*(q*b)+x by omega,lo x hx]
    by_cases h : x < a
    · rw [show 2*(q*b)+b+x-a = 2*(q*b)+(x+(b-a)) by omega,lo _ (by omega)]
      unfold tfPick tfMove
      rw [ite_eq_left (Or.inl (show a+q*b < b+q*b by omega)), Nat.add_comm b (q*b)]
    · rw [show 2*(q*b)+b+x-a = 2*(q*b)+b+(x-a) by omega,ih _ (by omega) (by omega)]
      have hh := (tfBounds a (b-a) q (x-a)).1
      unfold tfPick tfMove
      rw [ite_eq_left (Or.inl (show a+(q*b+tfStair a (b-a) q (x-a)) < b+q*b by omega)),
        Nat.add_comm b (q*b)]

lemma tfBefore (ha : 0 < a) (hab : a < b) (hd : b < 2*a) {q : ℕ} {f : Bool}
    (hi : tfHi a b q f) (x : ℕ) (hx : x < b) (hq : (q+1)*(b-a) < a)
    (ht : x+(q+1)*(b-a) < 2*a) :
    tfV a b f (2*((q+1)*b)+x) =
      ((q+1)*b+tfStair a (b-a) (q+1) x,(q+1)*b) := by
  by_cases h : x < a
  · exact tfLowPart ha hab hi x h
  rw [tfLowTie ha hab hd hi x hx (by omega),
    (tfCut a (b-a) (q+1) (x-a) hq).1 (by omega),
    (tfBounds a (b-a) (q+1) x).2.2 (by omega)]
  simp

lemma tfBlocks (ha : 0 < a) (hab : a < b) (hd : b < 2*a) (f : Bool)
    (q : ℕ) (hq : (q+1)*(b-a) < a) : tfLo a b q f ∧ tfHi a b q f := by
  induction q with
  | zero =>
    have h := tfLoZero ha hab hd f
    exact ⟨h, tfUpper ha hab h⟩
  | succ q ih =>
    rw [Nat.succ_mul (q+1)] at hq
    have hh := (ih (by omega)).2
    have hl : tfLo a b (q+1) f := by
      intro x hx
      exact tfBefore ha hab hd hh x hx (by omega) (by omega)
    exact ⟨hl,tfUpper ha hab hl⟩

lemma tfAllEarlier (ha : 0 < a) (hab : a < b) (hd : b < 2*a) (q : ℕ)
    (hq : q*(b-a) < a) (m : ℕ) (hm : m < 2*(q*b)) :
    tfV a b true m = tfV a b false m := by
  induction q with
  | zero => simp at hm
  | succ q ih =>
    rw [Nat.succ_mul q b] at hm
    by_cases h : m < 2*(q*b)
    · exact ih (by rw [Nat.succ_mul q] at hq; omega) h
    by_cases h' : m < 2*(q*b)+b
    · obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (show 2*(q*b) ≤ m by omega)
      rw [hx,(tfBlocks ha hab hd true q hq).1 x (by omega),
        (tfBlocks ha hab hd false q hq).1 x (by omega)]
    · obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (show 2*(q*b)+b ≤ m by omega)
      rw [hx,(tfBlocks ha hab hd true q hq).2 x (by omega),
        (tfBlocks ha hab hd false q hq).2 x (by omega)]



theorem wishpool_solution : wishpool_target_prop := by
  intro a b ha hab hd hn
  let n := a/(b-a)
  have hn0 : 0 < n := Nat.div_pos (by omega) (by omega)
  have hmod := Nat.mod_add_div a (b-a)
  rw [mul_comm (b-a)] at hmod
  have hr := Nat.mod_lt a (by omega : 0 < b-a)
  have e : n*(b-a) = n*b - n*a := Nat.mul_sub _ _ _
  have he : n*a ≤ n*b := Nat.mul_le_mul_left n hab.le
  have hne := hn n hn0
  rw [Nat.succ_mul n a] at hne
  change a%(b-a) + n*(b-a) = a at hmod
  have hq : n*(b-a) < a := by omega
  have hj : a < n*(b-a)+(b-a) := by omega
  let x := 2*a-n*(b-a)
  have hx : a ≤ x := by unfold x; omega
  have hy : x < b := by unfold x; omega
  refine ⟨n,2*(n*b)+x,hn0,?_,?_,?_,?_,?_⟩
  · rw [Nat.succ_mul n a]; omega
  · rw [Nat.add_mul n 2 a,Nat.succ_mul n b]; omega
  · rw [Nat.add_mul n 2 a]; unfold x; omega
  · change tfV a b true (2*(n*b)+x) ≠ tfV a b false (2*(n*b)+x)
    obtain ⟨q,eq⟩ := Nat.exists_eq_succ_of_ne_zero hn0.ne'
    change n = q + 1 at eq
    have hh (f : Bool) : tfV a b f (2*(n*b)+x) =
        (n*b+a,n*b+if f then tfStair a (b-a) n (x-a) else 0) := by
      rw [eq]
      exact tfLowTie ha hab hd (tfBlocks ha hab hd f q (by rw [← eq]; exact hq)).2 x hy hx
    rw [hh,hh]
    have h := (tfCut a (b-a) n (x-a) hq).2 (by unfold x; omega)
    simp
    omega
  · intro m hm
    change tfV a b true m = tfV a b false m
    by_cases h : m < 2*(n*b)
    · exact tfAllEarlier ha hab hd n hq m h
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show 2*(n*b) ≤ m by omega)
    obtain ⟨q,eq⟩ := Nat.exists_eq_succ_of_ne_zero hn0.ne'
    change n = q + 1 at eq
    have hh (f : Bool) : tfV a b f (2*(n*b)+u) =
        (n*b+tfStair a (b-a) n u,n*b) := by
      have hhq : (q+1)*(b-a) < a := by rw [← eq]; exact hq
      have ht : u+n*(b-a) < 2*a := by unfold x at hm; omega
      rw [eq] at ht ⊢
      exact tfBefore ha hab hd (tfBlocks ha hab hd f q hhq).2 u (by omega) hhq ht
    rw [hu,hh,hh]
