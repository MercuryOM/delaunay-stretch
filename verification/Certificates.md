# Certificate index

These 105 source locations are entry points into families of proofs. The six numbers follow the later manuscript. The source keys also work in the v4 verification package. A single declaration need not prove an entire certificate. The export inventory records presence, not a separate proof check.

[Download the TSV](Certificate-entries.tsv) · [Verification guide](README.md)

## 3.2 · Trajectory, Hessian and signs

Key | What to inspect | Lean declaration
---|---|---
A1 | Trajectory, uniqueness and continuous dependence | [`DT.Path19.family_exists`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Family19.lean#L25-L34)
A1 | Trajectory, uniqueness and continuous dependence | [`DT.Path19.Central.tube`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Family19.lean#L35-L36)
A1 | Trajectory, uniqueness and continuous dependence | [`DT.Path19.Central.jet`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Family19.lean#L48-L56)
A1 | Trajectory, uniqueness and continuous dependence | [`DT.Path19.Central.unique`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/RoundCore19.lean#L12-L21)
A1 | Trajectory, uniqueness and continuous dependence | [`DT.Path19.path_joint`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Depend19.lean#L34-L63)
A1 | Trajectory, uniqueness and continuous dependence | [`DT.Path19.jointM`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Valley19.lean#L30-L54)
A1 | Trajectory, uniqueness and continuous dependence | [`DT.Path19.value_cts`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Valley19.lean#L57-L76)
A2 | Contact box and stationary point | [`DT.Path19.Central.root`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Minimum19.lean#L11-L33)
A2 | Contact box and stationary point | [`DT.Path19.valley_taylor`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Minimum19.lean#L40-L65)
A2 | Contact box and stationary point | [`DT.Anchored19.root_table_existsUnique_and_tight`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Anchored19.lean#L3686-L4152)
A2 | Contact box and stationary point | [`DT.Path19.hess_bound`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Quadratic19.lean#L34-L37)
A3 | Endpoint enclosures and strict signs | [`DT.Layer20.sign_left`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/ExactParameter20.lean#L13-L31)
A3 | Endpoint enclosures and strict signs | [`DT.Layer20.sign_right`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/ExactParameter20.lean#L32-L50)
A3 | Endpoint enclosures and strict signs | [`DT.Lean20J.chain_bracket_sound`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Lean20J.lean#L1937-L2055)
A3 | Endpoint enclosures and strict signs | [`DT.Lean20J.ulo_xH_xG_tight`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Lean20J.lean#L2357-L2404)
A3 | Endpoint enclosures and strict signs | [`DT.Lean20J.uhi_xH_xG_tight`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Lean20J.lean#L2635-L2682)
A3 | Endpoint enclosures and strict signs | [`DT.Lean20I.left_sign_of_j26`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Lean20I.lean#L1431-L1434)
A3 | Endpoint enclosures and strict signs | [`DT.Lean20I.right_sign_of_j26`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Lean20I.lean#L1436-L1439)

## 6.2 · Continuation and margins

Key | What to inspect | Lean declaration
---|---|---
P2 | Analytic profile and its tangent | [`DT.Path19.b0_tangent_dom_of_odeK0`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Lean19G.lean#L492-L501)
P2 | Analytic profile and its tangent | [`DT.Anchored19.ode_x_tight_enclosure_from_barrier`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Anchored19.lean#L2726-L2772)
P2 | Analytic profile and its tangent | [`DT.CurveH.prop1_F_0_mono_on_I`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Curve19H.lean#L324-L342)

## 6.3 · Polynomial and boundary tests

Key | What to inspect | Lean declaration
---|---|---
P3 | Polynomial, minimum and seams | [`DT.Lean17J.Dmin_attained`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Lean17J.lean#L261-L266)
P3 | Polynomial, minimum and seams | [`DT.Lean17J.K_pw_eq_B_at_right_angle`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Lean17J.lean#L1581-L1588)
P3 | Polynomial, minimum and seams | [`DT.Lean17J.K_pw_eq_B_on_yLo_seam`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Lean17J.lean#L1662-L1674)
P3 | Polynomial, minimum and seams | [`DT.Lean17J.K_pw_theta_jump_nonpos`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Lean17J.lean#L1679-L1696)
P4 | Derivative of the outer profile | [`DT.Safe23.cj`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Joined23.lean#L14-L14)
P4 | Derivative of the outer profile | [`DT.Safe23.actual_nonneg`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Joined23.lean#L10-L12)
P4 | Derivative of the outer profile | [`DT.Path19.pathF_B_mono_of_CJ_on_Ioo`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Lean19I.lean#L422-L434)
P4 | Derivative of the outer profile | [`DT.Lanes23.apply_check`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Checks23.lean#L27-L41)

## 7.1 · Switch inequalities

Key | What to inspect | Lean declaration
---|---|---
W1 | Reduction of a change of side | [`DT.Path19.acute`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Switch19.lean#L18-L44)
W1 | Reduction of a change of side | [`DT.Path19.mirror_touch`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Switch19.lean#L46-L55)
W1 | Reduction of a change of side | [`DT.Path19.contact_main`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Switch19.lean#L76-L92)
W1 | Reduction of a change of side | [`DT.Path19.acute_both_curves_bundle`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Lean19E.lean#L159-L180)
W1 | Reduction of a change of side | [`DT.Path19.obtuse_switch_FK`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Lean19F.lean#L560-L573)
W2 | Polynomial comparison and separators | [`DT.Fast24.base`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Upper24.lean#L35-L43)
W2 | Polynomial comparison and separators | [`DT.Fast24.both_sides`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Dual24.lean#L79-L88)
W2 | Polynomial comparison and separators | [`DT.Fast24.full`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Stage24.lean#L67-L74)
W2 | Polynomial comparison and separators | [`DT.Lean24C.tiny_switch`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Lean24C.lean#L223-L408)
W2 | Polynomial comparison and separators | [`DT.Fast24.first_piece`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/First24.lean#L14-L47)
W2 | Polynomial comparison and separators | [`DT.Fast24.middle`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Middle24.lean#L123-L123)
W3 | Ratio bound, mixed cases and local minimum | [`DT.Mixed22.mix`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Mixed22.lean#L66-L104)
W3 | Ratio bound, mixed cases and local minimum | [`DT.Mixed22.from_zone`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Mixed22.lean#L47-L64)
W3 | Ratio bound, mixed cases and local minimum | [`DT.Half22.rational_bound`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Ratio22.lean#L83-L109)
W3 | Ratio bound, mixed cases and local minimum | [`DT.Half22.pocket_subset`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Hole22.lean#L39-L56)
W3 | Ratio bound, mixed cases and local minimum | [`DT.Half22.exterior`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Exterior22.lean#L187-L187)
W3 | Ratio bound, mixed cases and local minimum | [`DT.Path19.acute_mixed_K_pw_le`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Lean19D.lean#L304-L334)
W4 | The central window | [`DT.Central22.central`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Central22.lean#L18-L18)
W4 | The central window | [`DT.Central22.all_tests`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Central22.lean#L13-L13)
W4 | The central window | [`DT.Path19.prop_threeZ`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Trace21.lean#L64-L81)
W4 | The central window | [`DT.Path19.prop3Phi_nonpos_of_split`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Lean19M.lean#L731-L747)
W4 | The central window | [`DelaunayLean.ExactUpper.obtuse_central_window`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/DelaunayLean/ExactUpper.lean#L250-L287)

## 9.1 · Separation and empty disks

Key | What to inspect | Lean declaration
---|---|---
G1 | Geometry of the first pieces | [`DT.Layer20.Plan.geometry`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Geometry21.lean#L26-L46)
G1 | Geometry of the first pieces | [`DT.Radial21.realized`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Centers21.lean#L42-L53)
G1 | Geometry of the first pieces | [`DT.Radial21.layout`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Centers21.lean#L54-L54)
G1 | Geometry of the first pieces | [`DT.Layer20.Plan.mirror_clear`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Layout20.lean#L53-L65)
G2 | Empty disks and distinct boundary sets | [`DT.GP26.separated`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Separate26.lean#L48-L55)
G2 | Empty disks and distinct boundary sets | [`DT.GP26.unique_index`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Separate26.lean#L13-L29)
G2 | Empty disks and distinct boundary sets | [`DT.GP26.no_terminals`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Separate26.lean#L31-L46)
G2 | Empty disks and distinct boundary sets | [`DT.RealConfigJointData.global_empty_all`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/R12K.lean#L1123-L1163)
G2 | Empty disks and distinct boundary sets | [`DT.GP26.no_lag`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Split26.lean#L83-L97)
T1 | Enclosures for the track coordinates | [`DT.Radial21.approximation`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Tracked21.lean#L54-L61)
T1 | Enclosures for the track coordinates | [`DT.Radial21.frame_ok`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Frames21.lean#L30-L39)
T1 | Enclosures for the track coordinates | [`DT.Radial21.labels`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Frames21.lean#L71-L82)
T1 | Enclosures for the track coordinates | [`DT.Radial21.center`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Frames21.lean#L84-L89)
T1 | Enclosures for the track coordinates | [`DT.Radial21.Gok`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Centers21.lean#L35-L36)
T1 | Enclosures for the track coordinates | [`DT.Radial21.Hok`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Centers21.lean#L37-L38)

## 9.4 · Local comparisons and exclusion of shortcuts

Key | What to inspect | Lean declaration
---|---|---
G6 | Comparison sets and the two exceptions | [`DT.Tiles25.nodeD`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Hinge25.lean#L17-L17)
G6 | Comparison sets and the two exceptions | [`DT.Tiles25.duet`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Hinge25.lean#L18-L22)
G6 | Comparison sets and the two exceptions | [`DT.Tiles25.nodeL`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Fold25.lean#L50-L50)
G6 | Comparison sets and the two exceptions | [`DT.Lean23J.tiles_rep_transfer_pool`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Lean23J.lean#L159-L163)
G6 | Comparison sets and the two exceptions | [`DT.Lean24M.headPart`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Lean24M.lean#L208-L216)
G6 | Comparison sets and the two exceptions | [`DT.Lean24M.unitPart`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Lean24M.lean#L222-L230)
G7 | Coverage of the 584 comparisons | [`DT.Tiles25.complete`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Joined25.lean#L148-L162)
G7 | Coverage of the 584 comparisons | [`DT.Tiles25.all_pairs`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Joined25.lean#L164-L164)
G7 | Coverage of the 584 comparisons | [`DT.Lean24M.SplitCompare1.toCompareOne`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Lean24M.lean#L568-L575)
G7 | Coverage of the 584 comparisons | [`DT.Layer20.Plan.comparisons`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Round21.lean#L27-L28)
T2 | Differences at close parameters | [`DT.Tiles25.factor_ok`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Drift25.lean#L20-L25)
T2 | Differences at close parameters | [`DT.Tiles25.variation`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Drift25.lean#L41-L64)
T2 | Differences at close parameters | [`DT.Tiles25.precise_ok`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Precise25.lean#L46-L74)
T3 | Subdivision and coverage of a pair | [`DT.Tiles25.done`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Test25.lean#L49-L75)
T3 | Subdivision and coverage of a pair | [`DT.Tiles25.win`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Test25.lean#L79-L83)
T3 | Subdivision and coverage of a pair | [`DT.Tiles25.children`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Cell25.lean#L95-L100)
T3 | Subdivision and coverage of a pair | [`DT.Tiles25.root_set`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Cell25.lean#L93-L94)
T3 | Subdivision and coverage of a pair | [`DT.Tiles25.total`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Sail25.lean#L54-L55)
T4 | Distance and support exclusion | [`DT.Tiles25.Admit.excludes`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Wind25.lean#L83-L106)
T4 | Distance and support exclusion | [`DT.Tiles25.wind_neighbor`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Wind25.lean#L34-L38)
T4 | Distance and support exclusion | [`DT.support_tangent`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Tangent.lean#L14-L23)
T4 | Distance and support exclusion | [`DT.Tiles25.gap_ok`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Span25.lean#L72-L79)
T4 | Distance and support exclusion | [`DT.Tiles25.Admit.middle`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Triple25.lean#L12-L31)
T4 | Distance and support exclusion | [`DT.Tiles25.inc_by_dot`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Block25.lean#L23-L27)
T5 | Joint limits on a track and a ray | [`DT.Tiles25.trap`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Orbit25.lean#L51-L64)
T5 | Joint limits on a track and a ray | [`DT.Tiles25.LockCone.ratio`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Orbit25.lean#L74-L119)
T5 | Joint limits on a track and a ray | [`DT.Tiles25.GapCone.metric`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Orbit25.lean#L28-L39)
T5 | Joint limits on a track and a ray | [`DT.Tiles25.average`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Stamp25.lean#L72-L83)
T5 | Joint limits on a track and a ray | [`DT.Tiles25.caught`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Brace25.lean#L35-L82)
T5 | Joint limits on a track and a ray | [`DT.Tiles25.k02a03_ok`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Edge2R3M25.lean#L24-L32)
T6 | Two curves at a common corner | [`DT.Lean25L.wide_wedge`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Lean25L.lean#L82-L104)
T6 | Two curves at a common corner | [`DT.Lean25L.lower_turn_near_four_of_ray`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Lean25L.lean#L808-L945)
T6 | Two curves at a common corner | [`DT.Lean25L.tiles_rep1_lower_turn_near_K`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Lean25L.lean#L1118-L1139)
T6 | Two curves at a common corner | [`DT.Lean25L.tiles_rep_lower_turn_near_pool`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Lean25L.lean#L1142-L1161)
T6 | Two curves at a common corner | [`DT.Tiles25.hook0`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Hinge25.lean#L63-L64)
T6 | Two curves at a common corner | [`DT.Tiles25.hook1`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Hinge25.lean#L65-L66)
T6 | Two curves at a common corner | [`DT.Tiles25.seam_done`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Hinge25.lean#L68-L80)
T6 | Two curves at a common corner | [`DT.Tiles25.e0L`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Fold25.lean#L36-L41)
T6 | Two curves at a common corner | [`DT.Tiles25.e1L`](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v3/src/Fold25.lean#L43-L48)
