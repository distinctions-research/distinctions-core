module

public import LongCycles

@[expose] public section

/-!
# A certificate for the uniform shuffle

All counts have the common denominator 1000!. At each smaller deck size j
the count is padded by the factor 1000! / j!, which is an integer.
If F is the prefix sum of these counts, the recurrence follows by exposing
the cycle of the first letter. The proof takes the recurrence as input.
-/

namespace LongCycles

def step (f : Nat → Nat) (i : Nat) := f (i+1) - f i

structure PrefixCounts (K n total : Nat) where
  f : Nat → Nat
  start : step f 0 = total
  mono : ∀ i ≤ n, f i ≤ f (i+1)
  recurrence : ∀ i ≤ n, 0 < i → i * step f i = f i - f (i-K)

theorem interval_bound {p u : Nat → Nat} {a b i j : Nat}
    (mon : ∀ k < j, p k ≤ p (k+1)) (inc : ∀ k < j, u k ≤ u (k+1))
    (h : ∀ k < j, a * step p k ≤ b * step u k) (hi : i ≤ j) :
    a * (p j - p i) ≤ b * (u j - u i) := by
  induction j with
  | zero => have := Nat.eq_zero_of_le_zero hi; simp [this]
  | succ j ih =>
    by_cases he : i = j+1
    · simp [he]
    have old := ih (fun k hk => mon k (by omega)) (fun k hk => inc k (by omega))
      (fun k hk => h k (by omega)) (by omega)
    have cur := h j (by omega)
    have pm := mon j (by omega)
    have um := inc j (by omega)
    have aux (v : Nat → Nat) (hv : ∀ k < j+1, v k ≤ v (k+1)) : v i ≤ v j := by
      have hil : i ≤ j := by omega
      clear old cur pm um ih mon inc h hi he
      induction j with
      | zero => have := Nat.eq_zero_of_le_zero hil; simp [this]
      | succ j ih =>
        by_cases e : i = j+1
        · rw [e]; exact Nat.le_refl _
        exact Nat.le_trans (ih (fun k hk => hv k (by omega)) (by omega)) (hv _ (by omega))
    have p0 := aux p mon
    have u0 := aux u inc
    rw [show p (j+1)-p i = (p j-p i)+step p j by unfold step; omega,
        show u (j+1)-u i = (u j-u i)+step u j by unfold step; omega,
        Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add old cur

theorem prefix_bound {n K total : Nat} (P : PrefixCounts K n total) (u : Nat → Nat)
    (good : ∀ i ≤ n, u i ≤ u (i+1) ∧ u i - u (i-K) ≤ i * step u i)
    (j : Nat) (hj : j ≤ n) : step u 0 * step P.f j ≤ total * step u j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases h : j = 0
    · rw [h,P.start,Nat.mul_comm]; exact Nat.le_refl _
    have w : step u 0 * (P.f j - P.f (j-K)) ≤ total * (u j - u (j-K)) :=
      interval_bound (fun i hi => P.mono i (by omega))
        (fun i hi => (good i (by omega)).1) (fun i hi => ih i hi (by omega)) (by omega)
    apply Nat.le_of_mul_le_mul_left _ (show j > 0 by omega)
    rw [Nat.mul_left_comm j, P.recurrence j hj (by omega), Nat.mul_left_comm j total]
    exact Nat.le_trans w (Nat.mul_le_mul_left _ (good j hj).2)
/-- Each 40-bit slot holds a cumulative upper count. The generator uses
    u(0) = 0, u(1) = 10^9, u(j+1) = u(j) + ceil((u(j) - u(j-190))/j).
    Negative indices read as 0. Lean rechecks all 1000 inequalities. -/
def chunk : Nat → Nat
  | 0 => 0x737be760006fc23ac0006c088e2000684ee18000649534e00060db8840005d21dba00059682f000055ae82600051f4d5c0004e3b2920004a817c800046c7cfe000430e2340003f5476a0003b9aca000037e11d6000342770c000306dc420002cb417800028fa6ae0002540be4000218711a0001dcd6500001a13b86000165a0bc00012a05f20000ee6b280000b2d05e000077359400003b9aca000000000000
  | 1 => 0xeab17b6000e6f7cec000e33e222000df84758000dbcac8e000d8111c4000d4576fa000d09dc30000cce4166000c92a69c000c570bd2000c1b7108000bdfd63e000ba43b74000b68a0aa000b2d05e0000af16b16000ab5d04c000a7a3582000a3e9ab8000a02ffee0009c7652400098bca5a0009502f9000091494c60008d8f9fc00089d5f32000861c468000826299e0007ea8ed40007aef40a000773594000
  | 2 => 0x161e70f60015e2d62c0015a73b6200156ba09800153005ce0014f46b040014b8d03a00147d35700014419aa6001405ffdc0013ca651200138eca480013532f7e00131794b40012dbf9ea0012a05f20001264c456001229298c0011ed8ec20011b1f3f8001176592e00113abe640010ff239a0010c388d0001087ee0600104c533c001010b872000fd51da8000f9982de000f5de814000f224d4a000ee6b28000
  | 3 => 0x1d91ca36001d562f6c001d1a94a2001cdef9d8001ca35f0e001c67c444001c2c297a001bf08eb0001bb4f3e6001b79591c001b3dbe52001b022388001ac688be001a8aedf4001a4f532a001a13b8600019d81d9600199c82cc001960e8020019254d380018e9b26e0018ae17a40018727cda001836e2100017fb47460017bfac7c00178411b200174876e800170cdc1e0016d14154001695a68a00165a0bc000
  | 4 => 0x250523760024c988ac00248dede20024525318002416b84e0023db1d8400239f82ba002363e7f00023284d260022ecb25c0022b117920022757cc8002239e1fe0021fe47340021c2ac6a00218711a000214b76d600210fdc0c0020d44142002098a67800205d0bae00202170e4001fe5d61a001faa3b50001f6ea086001f3305bc001ef76af2001ebbd028001e80355e001e449a94001e08ffca001dcd650000
  | 5 => 0x2c787cb6002c3ce1ec002c014722002bc5ac58002b8a118e002b4e76c4002b12dbfa002ad74130002a9ba666002a600b9c002a2470d20029e8d6080029ad3b3e002971a07400293605aa0028fa6ae00028bed016002883354c0028479a8200280bffb80027d064ee002794ca240027592f5a00271d94900026e1f9c60026a65efc00266ac43200262f29680025f38e9e0025b7f3d400257c590a002540be4000
  | 6 => 0x334f4cc805331cf34b6d32ea55131c32b771cf75328449301f3250dae407321d26995b31e92bfd8831b4eabd37318062844c314b92fddf31167bd43f30e11cb0ea30ab753c8c3075851efd303f4bff3d3008c983712fd1fd50df2f9ae70bec2f638658192f2bdad7fd2ef3e42d442ebba1f8ac2e8313da002e4a3970142e111258c22dd79e30e72d9ddc945e2d63cd1dfc2d296f678d2ceec309cf2cb3c79c6e
  | 7 => 0x3913775b9b38e9203fa338be8d10bb3893bd921a3868b1867b383d68b01c3811e2d0bd37e61fa99e37ba1efb7d378de086953761640a9c3734a946c33707aff9b136da77e18536ad00bbd1367f4a459c3651543b5c36231e58f835f4a859c335c5f1f87d3596faef4e3567c2f7c8353849cae235088f20f734d892b1c334a85434623477d35f4f34470fe86034160984c433e4bfe90233b332c8f5338161d7cc
  | 8 => 0x3de7a5bd4f3dc45dd8133da0e098a03d7d2dcf093d59454b0b3d3526dc0c3d10d2511a3cec4778e93cc78621d43ca28e19d93c7d5f2e9c3c57f92d633c325be3153c0c871c3c3be67aa4ff3bc03649273b99b9d4183b730510d43b4c17c9f93b24f1c9be3afd92d9f33ad5fac4023aae2950ea3a861e49413a5dd975323a355a9c793a0ca1866639e3adf9da39ba7fbd4439911696a23967724b7f393d92a0f2
  | 9 => 0x41e6b85b0d41c9c01e9341ac97e64b418f3f8b754171b6e7124153fdd1e4413614246d4117f9b6ed40f9ae616540db31fb9340bc845cf3409da55cbd407e94d1e5405f52931c403fde76ce402038531f40005ffdee3fe0554cd33fc018151e3f9fa82bd63f7f0565b93f5e2f973a3f3d2694823f1bea316f3efa7a41923ed8d6982e3eb6ff083a3e94f3645c3e72b37eed3e503f29f43e2d9637273e0ab877ea
  | 10 => 0x452623619f450edffe5544f771025444dfd64da244c80fc01544b01d39534497fe98d4447fb3bdde44673c8787444e98d4b44435c88419441ccb74364403a1835b43ea4a8fa343d0c676f843b715170e439d364d65438329f7494368eff1d1434e8819de4333f24c1b43192e64fc42fe3c40be42e31bbb6742c7ccb0c342ac4efc674290a279ae4274c703ba4258bc7573423c82a9844220197a5f420380c23a
  | 11 => 0x47b76d229647a55eaa9747932876584780ca357a476e43cd01475b9521cd4748be189b4735be96014722967e70470f45b63446fbcc217446e829a42f46d45e223e46c0697f5346ac4b9ef94698046494468393b360466ef96e70465a3578b0464547b4e2463030059f461aee4d574605826e5045efec4aa645da2bc44a45c440bd0345ae2b166c4597eab1f445817f70df456ae93445455427dd10453d3b4bfe
  | 12 => 0x49ae19c28849a06bfa1949929f39aa4984b3439f4976a7d9df49687cbdd1495a31b05b494bc671e3493d3ac24c492e8e60f2491fc10cae4910d283cf4901c2841c48f290cad148e33d149f48d3c71da848c42ea17f48b4735b2748a4950510489493591548846e107b487424e3f14863b78b8b485325bec348426f3475483193a2e0482092bfa0480f6c3fb047fe1fd76647ecad3a7347db141bde47c9542e04
  | 13 => 0x4b29364e7a4b1ef2ef044b1497645a4b0a237e284aff970bbf4af4f1dc154aea33bdc54adf5c7f0b4ad46bedc64ac961d7754abe3e09384ab3004fcd4aa7a877914a9c364c7e4a90a99a294a85022bc44a793fcc194a6d62458c4a616962194a5554eb534a4924aa624a3cd868044a306fec8a4a23eaffd74a174969604a0a8af02949fdaf5ac749f0b66f5c49e39ff39649d66bacaf49c9195f6b49bba8d017
  | 14 => 0x4c43ef39154c3c5530204c34a85e7a4c2ce89d864c2515c6634c1d2fb1ec4c153638b94c0d29331d4c050879244bfcd3e2954bf48b46f04bec2e7d6c4be3bd5cfa4bdb37bc424bd29d71a04bc9ee53294bc12a36a54bb850f1914baf62591f4ba65e42324b9d4481604b9414eaf14b8acf52de4b81738cd04b78016c1e4b6e78c3cf4b64d966984b5b2326da4b5155d6a34b477147ac4b3d754b584b3361b2b5
  | 15 => 0x4d13c6a67d4d0e3bbe164d08a263094d02fa76034cfd43d77e4cf77e67c04cf1aa06dd4cebc694b24ce5d3f0ea4cdfd1fafa4cd9c092204cd39f95664ccd6ee39f4cc72e5b664cc0dddb1f4cba7d40f64cb40c6ae04cad8b36974ca6f9819d4ca057293a4c99a40a7c4c92e002354c8c0aecfd4c8524a72f4c7e2d0cea4c7723fa104c70094a464c68dcd8f34c619e813e4c5a4e1e114c52eb8a154c4b769fb4
  | 16 => 0x4daa0d00004da61428364da21068144d9e01a5df4d99e7c7b34d95c2b3864d91924f254d8d5680344d890f2c304d84bc386c4d805d8a114d7bf3061f4d777c916c4d72fa10a44d6e6b68484d69d07cae4d652932004d60756c3d4d5bb50f384d56e7fe984d520e1dd64d4d27503e4d483378f04d43327add4d3e2438c84d390895454d33df72ba4d2ea8b35d4d296439344d2411e6154d1eb19ba74d19433b5e
  | 17 => 0x4e14e462264e1216e32b4e0f41682f4e0c63dc034e097e29424e06903a504e0399f9724e009b50cc4dfd942a634dfa84701b4df76c0bb84df44ae6dd4df120eb0d4dedee01a94deab213f04de76d0b004de41ecfd54de0c74b4a4ddd6666154dd9fc08cc4dd6881be04dd30a879f4dcf8334354dcbf209a94dc856efdf4dc4b1ce954dc1028d664dbd4913c74db98549094db5b714574db1de5cb64dadfb0906
  | 18 => 0x4e5fe3250d4e5dee03974e5bf327d04e59f282494e57ec036f4e55df9b864e53cd3aab4e51b4d0d24e4f964dc74e4d71a12d4e4b46ba7d4e491589064e46ddfbed4e44a0022d4e425b8a954e401083c84e3dbedc3d4e3b6682404e390763ee4e36a16f374e343491dd4e31c0b9734e2f45d35f4e2cc3ccd54e2a3a92db4e27aa12454e251237b74e2272efa34e1fcc26484e1d1dc7b44e1a67bfc24e17a9fa17
  | 19 => 0x4e9402a3684e92a83edf4e9149c5b74e8fe72ca94e8e8068514e8d156d304e8ba62fa84e8a32a3ff4e88babe5d4e873e72cd4e85bdb53b4e843879744e82aeb3284e812055e84e7f8d55244e7df5a42d4e7c5936364e7ab7fe4f4e7911ef694e7766fc544e75b717be4e740234344e724844224e708939d14e6ec507674e6cfb9ee84e6b2cf2344e6958f3084e677f92fd4e65a0c3884e63bc75f84e61d29b78
  | 20 => 0x4eb7d716234eb6ea66764eb5fad6584eb5085d8e4eb412f3c84eb31a90a14eb21f2b9d4eb120bc2d4eb01f39aa4eaf1a9b574eae12d8634ead07e7e44eabf9c0db4eaae85a324ea9d3aabc4ea8bba9334ea7a04c3c4ea6818a634ea55f5a1c4ea439b1c34ea310879d4ea1e3d1d44ea0b3867a4e9f7f9b894e9e4806e14e9d0cbe484e9bcdb76a4e9a8ae7da4e994445114e97f9c46c4e96ab5b2d4e9558fe7d
  | 21 => 0x4ed02ecfc64ecf8efa2b4eceed24594ece49485b4ecda3602a4eccfb65b04ecc5152c74ecba521394ecaf6cabf4eca4649024ec993959b4ec8deaa114ec8277fdb4ec76e105f4ec6b254f14ec5f446d44ec533df3a4ec47117434ec3abe7fd4ec2e44a644ec21a37624ec14da7ce4ec07e946e4ebfacf5f44ebed8c4ff4ebe01fa1c4ebd288dc54ebc4c78604ebb6db23f4eba8c33a14eb9a7f4b14eb8c0ed86
  | 22 => 0x4ee088a0cd4ee01ddb1b4edfb1b6884edf442ed44eded53fb14ede64e4c74eddf319b04edd7fd9fc4edd0b212d4edc94eab94edc1d320a4edba3f27d4edb2927614edaaccbfa4eda2edb7f4ed9af51184ed92e27e14ed8ab5ae94ed826e5314ed7a0c1ac4ed718eb414ed68f5cc74ed60411094ed57702c34ed4e82ca24ed45789464ed3c513414ed330c5154ed29a99364ed2028a0a4ed16891e64ed0ccab12
  | 23 => 0x4eeb681af64eeb216eb14eead9d5464eea914bc14eea47cf244ee9fd5c694ee9b1f0804ee96588504ee91820b64ee8c9b6874ee87a468d4ee829cd894ee7d848334ee785b3374ee7320b394ee6dd4cd34ee68774944ee6307f014ee5d868954ee57f2dc14ee524caeb4ee4c93c6f4ee46c7e9e4ee40e8dbf4ee3af660e4ee34f03bb4ee2ed62ed4ee28a7fbe4ee226563f4ee1c0e2744ee15a20564ee0f20bd3
  | 24 => 0x4ef292f3c84ef26492e84ef23593164ef205f24d4ef1d5ae824ef1a4c5a34ef17335974ef140fc414ef10e177b4ef0da851a4ef0a642ec4ef0714eb84ef03ba63f4ef00547394eefce2f594eef965c4b4eef5dcbb24eef247b2c4eeeea684f4eeeaf90a84eee73f1bf4eee3789134eedfa541b4eedbc50484eed7d7b014eed3dd1a74eecfd51924eecbbf8124eec79c26e4eec36ade64eebf2b7b24eebaddd00
  | 25 => 0x4ef741e0bb4ef723b72d4ef70524074ef6e625e94ef6c6bb6f4ef6a6e3314ef6869bc24ef665e3b14ef644b9874ef6231bcb4ef60108fe4ef5de7f9c4ef5bb7e1d4ef59802f34ef5740c8d4ef54f99544ef52aa7ad4ef50535f64ef4df428a4ef4b8cbbe4ef491cfe24ef46a4d414ef44242204ef419acbf4ef3f08b594ef3c6dc234ef39c9d4d4ef371cd014ef34669634ef31a70924ef2ede0a74ef2c0b7b5
  | 26 => 0x4efa4a3b114efa36ca404efa2313fd4efa0f175a4ef9fad3674ef9e647314ef9d171c24ef9bc52214ef9a6e7514ef99130524ef97b2c224ef964d9bb4ef94e38134ef937461e4ef92002cc4ef9086d094ef8f083bf4ef8d845d44ef8bfb22a4ef8a6c7a04ef88d85114ef873e9554ef859f33f4ef83fa1a04ef824f3444ef809e6f44ef7ee7b754ef7d2af884ef7b681e94ef799f1524ef77cfc784ef75fa20c
  | 27 => 0x4efc3c90154efc30236b4efc23898d4efc16c1dd4efc09cbbb4efbfca6844efbef51954efbe1cc464efbd415f04efbc62de74efbb8137f4efba9c6084efb9b44d14efb8c8f264efb7da4514efb6e839a4efb5f2c464efb4f9d984efb3fd6d14efb2fd72e4efb1f9deb4efb0f2a414efafe7b674efaed90914efadc68f04efacb03b24efab960044efaa77d104efa9559fc4efa82f5ec4efa7050014efa5d6759
  | 28 => 0x4efd79d8ba4efd71f7b64efd69f98d4efd61ddd74efd59a42b4efd514c1e4efd48d5444efd403f2f4efd3789704efd2eb3964efd25bd2f4efd1ca5c84efd136ceb4efd0a12224efd0094f44efcf6f4e84efced31824efce34a454efcd93eb24efccf0e494efcc4b8874efcba3ce94efcaf9ae94efca4d2004efc99e1a54efc8ec94c4efc8388694efc781e6e4efc6c8aca4efc60cceb4efc54e43c4efc48d027
  | 29 => 0x4efe42581b4efe3d62634efe385a074efe333ec34efe2e10534efe28ce714efe2378d74efe1e0f3d4efe18915b4efe12fee84efe0d57994efe079b234efe01c9394efdfbe18e4efdf5e3d34efdefcfb94efde9a4f04efde363254efddd0a064efdd6993f4efdd0107a4efdc96f624efdc2b59f4efdbbe2d84efdb4f6b34efdadf0d64efda6d0e44efd9f96804efd98414b4efd90d0e54efd8944ed4efd819d00
  | 30 => 0x4efec01da94efebd043d4efeb9defc4efeb6adb94efeb370494efeb0267e4efeacd02b4efea96d224efea5fd344efea280324efe9ef5eb4efe9b5e2f4efe97b8cc4efe9405914efe90444a4efe8c74c44efe8896ca4efe84aa284efe80aea84efe7ca4144efe788a344efe7460d14efe7027b24efe6bde9d4efe6785584efe631ba84efe5ea1514efe5a16174efe5579bc4efe50cc024efe4c0ca94efe473b72
  | 31 => 0x4efedcb4e54efeda08ee4efed752b74efed492194efed1c6ee4efecef10f4efecc10544efec924964efec62dab4efec32b6a
  | _ => 0

def upper (j : Nat) := ((chunk (j/32)) >>> (40 * (j%32))) % (2^40)

def checkStep (u : Nat → Nat) (K i : Nat) : Bool :=
  decide (u i ≤ u (i+1) ∧ u i - u (i-K) ≤ i * (u (i+1) - u i))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem table_ok : (List.range 1001).all (checkStep upper 190) = true := by
  decide +kernel

theorem short_1000 {total : Nat} (p : PrefixCounts 190 1000 total) :
    10^9 * step p.f 1000 ≤ total * 175095 := by
  have h := prefix_bound p upper (by
    intro i hi
    have a := List.all_eq_true.mp table_ok i (List.mem_range.mpr (by omega))
    exact of_decide_eq_true a) 1000 (Nat.le_refl _)
  rw [show step upper 0 = 10^9 by decide +kernel,
      show step upper 1000 = 175095 by decide +kernel] at h
  exact h

/-- At most 18 parts in 100,000 total error. The uniform side requires
only the cycle recurrence and the matching count for this deck. -/
theorem thousand_cards {P M A : Type} [Zero A] [Add A]
    (D : Counting P M 1000) (S : Spectrum D A)
    (size : (D.windows 95).length * fact 95 * fact 905 = 2 * fact 1000)
    (p : PrefixCounts 190 1000 D.deck.length)
    (counts : step p.f 1000 = shortCount D 95) :
    100000 * (longMass D S 95 + shortCount D 95) ≤ 18 * D.deck.length := by
  have a := rare_1000 D S size
  have b := short_1000 p
  rw [counts] at b
  omega

end LongCycles
