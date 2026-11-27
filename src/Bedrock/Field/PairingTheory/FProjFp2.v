(** * FProjFp2.v — Fp2 = F q [u]/(u^2 + 1) as a Rocq field, and the
    projective Miller steps preserved over [Fp2_Z].

    For a prime [q] with [q mod 4 = 3], pairs over [F q] with the
    multiplication [(a, b) (c, d) = (ac - bd, ad + bc)] form a field.
    The inverse is [zfp2_inv] read through [fp2z_to_F]; its law is the
    Z-level [zfp2_inv_left] of [ZFInv].  With [Add Field], the doubling
    and mixed-addition identities of [Projective.double_step_proj] and
    [Projective.add_step_proj] close by [field] after the [Fp2_Z]
    expressions are transported by the homomorphism lemmas below.
    These lemmas discharge the two simulation lemmas of [MillerEquiv]. *)

From Stdlib Require Import ZArith.ZArith.
From Stdlib Require Import micromega.Lia.
From Stdlib Require Import Ring_theory Field_theory Field_tac.
From Stdlib Require Import Znumtheory.
Require Import Crypto.Spec.ModularArithmetic.
Require Import Crypto.Arithmetic.ModularArithmeticTheorems.
Require Import Crypto.Arithmetic.PrimeFieldTheorems.
Require Import Crypto.Algebra.Hierarchy.
Require Import Crypto.Algebra.Field.
Require Import Bedrock.Field.PairingTheory.ZModTower.
Require Import Bedrock.Field.PairingTheory.CanonicityHelpers.
Require Import Bedrock.Field.PairingTheory.ZFInv.
Require Import Bedrock.Field.PairingTheory.FProjBridge.

Section FProjFp2.
  Context {q : positive} {prime_q : Znumtheory.prime (Z.pos q)}.
  Context (q_3mod4 : Z.pos q mod 4 = 3).

  Local Notation P := (Z.pos q).

  Add Field _fq_field : (Algebra.Field.field_theory_for_stdlib_tactic (T:=F q))
    (morphism (F.ring_morph q),
     constants [F.is_constant],
     div (F.morph_div_theory q),
     power_tac (F.power_theory q) [F.is_pow_constant]).

  Lemma q_gt_2 : 2 < P.
  Proof.
    pose proof (prime_ge_2 _ prime_q). pose proof (Z.div_mod P 4 ltac:(lia)).
    rewrite q_3mod4 in *. lia.
  Qed.

  (** ** The field [K = F q * F q]. *)

  Definition K : Type := (F q * F q)%type.
  Definition kzero : K := (F.zero, F.zero).
  Definition kone : K := (F.one, F.zero).
  Definition kadd (x y : K) : K := ((fst x + fst y)%F, (snd x + snd y)%F).
  Definition ksub (x y : K) : K := ((fst x - fst y)%F, (snd x - snd y)%F).
  Definition kopp (x : K) : K := (F.opp (fst x), F.opp (snd x)).
  Definition kmul (x y : K) : K :=
    ((fst x * fst y - snd x * snd y)%F, (fst x * snd y + snd x * fst y)%F).
  Definition kinv (x : K) : K := fp2z_to_F q (zfp2_inv P (fp2F_to_Z q x)).
  Definition kdiv (x y : K) : K := kmul x (kinv y).

  Lemma K_ring : ring_theory kzero kone kadd kmul ksub kopp (@eq K).
  Proof.
    constructor; intros;
      repeat match goal with x : K |- _ => destruct x end;
      unfold kzero, kone, kadd, ksub, kopp, kmul; cbn [fst snd];
      f_equal; ring.
  Qed.

  (** [fp2z_to_F] is a homomorphism for the [zfp2] operations. *)
  Local Notation tF := (fp2z_to_F q).

  Lemma tF_add x y : tF (zfp2_add P x y) = kadd (tF x) (tF y).
  Proof. rewrite zfp2_add_to_F. destruct x, y; reflexivity. Qed.

  Lemma tF_sub x y : tF (zfp2_sub P x y) = ksub (tF x) (tF y).
  Proof. rewrite zfp2_sub_to_F. destruct x, y; reflexivity. Qed.

  Lemma tF_mul x y : tF (zfp2_mul P x y) = kmul (tF x) (tF y).
  Proof. rewrite zfp2_mul_to_F. destruct x, y; reflexivity. Qed.

  Lemma tF_sqr x : tF (zfp2_sqr P x) = kmul (tF x) (tF x).
  Proof. apply tF_mul. Qed.

  Lemma tF_inv x : fp2_canonical P x -> tF (zfp2_inv P x) = kinv (tF x).
  Proof. intros Hx. unfold kinv. rewrite fp2z_to_F_to_Z by exact Hx. reflexivity. Qed.

  Lemma tF_zero : tF (0, 0)%Z = kzero.
  Proof. unfold fp2z_to_F, kzero. cbn [fst snd]. reflexivity. Qed.

  Lemma tF_one : tF (1, 0)%Z = kone.
  Proof. unfold fp2z_to_F, kone. cbn [fst snd]. reflexivity. Qed.

  Lemma tF_inj x y :
    fp2_canonical P x -> fp2_canonical P y -> tF x = tF y -> x = y.
  Proof.
    intros Hx Hy H.
    rewrite <- (fp2z_to_F_to_Z q x Hx), <- (fp2z_to_F_to_Z q y Hy), H.
    reflexivity.
  Qed.

  Lemma fp2F_to_Z_canonical x : fp2_canonical P (fp2F_to_Z q x).
  Proof.
    destruct x as [a b]. unfold fp2F_to_Z, fp2_canonical. cbn [fst snd].
    pose proof (F.to_Z_range a ltac:(lia)) as Ha.
    pose proof (F.to_Z_range b ltac:(lia)) as Hb.
    split; lia.
  Qed.

  Lemma tF_nonzero x : x <> (0, 0)%Z -> fp2_canonical P x -> tF x <> kzero.
  Proof.
    intros Hx Hc H. apply Hx. apply tF_inj; [exact Hc | | ].
    - unfold fp2_canonical. cbn [fst snd]. pose proof q_gt_2. lia.
    - rewrite H, tF_zero. reflexivity.
  Qed.

  Lemma kone_neq_kzero : ~ kone = kzero.
  Proof.
    unfold kone, kzero. intros H. apply (f_equal (fun x => F.to_Z (fst x))) in H.
    cbn [fst] in H. unfold F.one, F.zero in H. rewrite !F.to_Z_of_Z in H.
    pose proof q_gt_2. rewrite !Z.mod_small in H by lia. lia.
  Qed.

  Lemma kinv_l x : x <> kzero -> kmul (kinv x) x = kone.
  Proof.
    intros Hx.
    set (z := fp2F_to_Z q x).
    assert (Hc : fp2_canonical P z) by apply fp2F_to_Z_canonical.
    assert (Hz : z <> (0, 0)%Z).
    { intros Hz0. apply Hx. rewrite <- (fp2F_to_Z_to_F q x). fold z.
      rewrite Hz0. apply tF_zero. }
    destruct z as [a b] eqn:Ez. destruct Hc as [Ha Hb]; cbn [fst snd] in Ha, Hb.
    pose proof (@zfp2_inv_left q prime_q q_3mod4 a b Ha Hb Hz) as Hl.
    apply (f_equal tF) in Hl. rewrite tF_mul, tF_one in Hl.
    unfold kinv. fold z.
    rewrite <- Ez in Hl.
    replace (tF z) with x in Hl by (unfold z; symmetry; apply fp2F_to_Z_to_F).
    exact Hl.
  Qed.

  Lemma K_field : field_theory kzero kone kadd kmul ksub kopp kdiv kinv (@eq K).
  Proof.
    constructor.
    - exact K_ring.
    - exact kone_neq_kzero.
    - reflexivity.
    - exact kinv_l.
  Qed.

  Add Field _K_field : K_field.

  (** Nonzero facts in [K]. *)
  Lemma kmul_nonzero x y : x <> kzero -> y <> kzero -> kmul x y <> kzero.
  Proof.
    intros Hx Hy H. apply Hy.
    replace y with (kmul (kmul (kinv x) x) y) by (rewrite kinv_l by exact Hx; ring).
    replace (kmul (kmul (kinv x) x) y) with (kmul (kinv x) (kmul x y)) by ring.
    rewrite H. ring.
  Qed.

  Lemma ktwo_nonzero : kadd kone kone <> kzero.
  Proof.
    unfold kadd, kone, kzero. intros H. apply (f_equal (fun x => F.to_Z (fst x))) in H.
    cbn [fst] in H. rewrite F.to_Z_add in H. unfold F.one, F.zero in H.
    rewrite !F.to_Z_of_Z in H. pose proof q_gt_2.
    rewrite (Z.mod_small 1), (Z.mod_small 0) in H by lia.
    rewrite Z.mod_small in H by lia. lia.
  Qed.

End FProjFp2.

(** ** Tactics for [Fp2_Z] identities.

    [fp2_canon] proves [fp2_canonical P e] for an expression [e] built from
    [zfp2] operations or a canonical hypothesis.  [fp2_to_K] transports the
    hypotheses and the goal into [K]. *)

Ltac fp2_canon :=
  repeat match goal with
  | |- fp2_canonical _ (zfp2_mul _ _ _) => apply zfp2_mul_canonical; lia
  | |- fp2_canonical _ (zfp2_sqr _ _) => apply zfp2_sqr_canonical; lia
  | |- fp2_canonical _ (zfp2_add _ _ _) => apply zfp2_add_canonical; lia
  | |- fp2_canonical _ (zfp2_sub _ _ _) => apply zfp2_sub_canonical; lia
  | |- fp2_canonical _ (zfp2_inv _ _) =>
      unfold zfp2_inv, fp2_canonical; cbn [fst snd];
      split; apply zfp_mul_canonical; lia
  | |- fp2_canonical _ _ => assumption
  end.

Ltac tF_rewrite :=
  repeat first
    [ rewrite tF_add | rewrite tF_sub | rewrite tF_sqr | rewrite tF_mul
    | rewrite tF_inv by fp2_canon ].

Ltac tF_rewrite_in H :=
  repeat first
    [ rewrite tF_add in H | rewrite tF_sub in H | rewrite tF_sqr in H
    | rewrite tF_mul in H | rewrite tF_inv in H by fp2_canon ].
